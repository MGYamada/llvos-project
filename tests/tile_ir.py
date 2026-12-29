"""Independent, lane-at-a-time test oracle for LLVOS's Tile IR 13.2 subset.

Only reads generated test fixtures. It has no CUDA or host JIT dependencies.
"""

import operator

from native import check

MASK = (1 << 64) - 1


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def take(self, size):
        result = self.data[self.pos:self.pos + size]
        check(len(result) == size, "short bytecode")
        self.pos += size
        return result

    def word(self):
        value = 0
        for shift in range(0, 70, 7):
            b = self.take(1)[0]
            value |= (b & 127) << shift
            if b < 128:
                return value
        raise ValueError("long varint")

    def align(self, width):
        n = -self.pos % width
        check(self.take(n) == b"\xcb" * n, "unexpected alignment bytes")

    def table(self, width):
        n = self.word()
        self.align(width)
        offsets = [int.from_bytes(self.take(width), "little") for _ in range(n)]
        entries = self.data[self.pos:]
        return [entries[a:b] for a, b in zip(offsets, offsets[1:] + [len(entries)])]


def read_tile(data):
    f = Reader(data)
    check(f.take(12) == b"\x7fTileIR\0\r\x02\0\0", "Tile IR header")
    sections = {}
    while tag := f.take(1)[0]:
        length, alignment = f.word(), f.word()
        f.align(alignment)
        sections[tag] = Reader(f.take(length))
    check(f.pos == len(data) and set(sections) == {129, 130, 132, 133}, sections)
    names = [s.decode() for s in sections[129].table(4)]
    constants = [int.from_bytes(c[1:], "little") for c in sections[132].table(8)]
    types = sections[133].table(4)
    entries = sections[130]
    kernels = {}
    for _ in range(entries.word()):
        name = names[entries.word()]
        signature = Reader(types[entries.word()])
        check(signature.word() == 16 and entries.word() == 2 and entries.word() == 0, name)
        argc = signature.word()
        code = entries.take(entries.word())
        kernels[name] = (code, argc, constants)
    check(entries.pos == len(entries.data) and list(kernels) == names, names)
    return kernels


def run_lane(kernel, block, lane, out, count, start, stride, src):
    code, argc, constants = kernel
    stream = Reader(code)
    word = stream.word
    regs = [out, count, start, stride] if src is None else [out, count, src]
    check(len(regs) == argc, argc)
    token = None

    def get():
        return regs[word()]

    def binary(op):
        return op(get(), get()) & MASK

    def signed(x):
        return x - (1 << 64) if x >> 63 else x

    while True:
        op = word()
        if op == 0x5C:
            check(word() == word() == 0 and stream.pos == len(code), "bad return")
            return
        word()  # result type
        if op == 0x30:  # get_tile_block_id
            word()
            word()
            regs.extend((block, 0, 0))
        elif op == 0x10:
            regs.append(constants[word()])
        elif op == 0x3A:
            regs.append(lane)
        elif op in (0x0B, 0x5B):  # broadcast, reshape
            regs.append(get())
        elif op == 0x25:
            check(word() == 0, "signed extension")
            regs.append(int(get()))
        elif op in (3, 0x4E, 0x68, 0x60):
            check(word() == 0, "unexpected integer flags")
            regs.append(binary({3: operator.add, 0x4E: operator.mul, 0x68: operator.sub, 0x60: operator.lshift}[op]))
        elif op == 0x61:
            value = signed(get()) if word() else get()
            regs.append((value >> get()) & MASK)
        elif op == 0x5F:
            cond, yes, no = get(), get(), get()
            regs.append(yes if cond else no)
        elif op in (4, 0x52, 0x6C):
            regs.append(binary({4: operator.and_, 0x52: operator.or_, 0x6C: operator.xor}[op]))
        elif op == 0x0F:
            pred = word()
            a, b = (signed(get()), signed(get())) if word() else (get(), get())
            regs.append([operator.eq, operator.ne, operator.lt, operator.le, operator.gt, operator.ge][pred](a, b))
        elif op == 0x51:
            regs.append((get(), get()))
        elif op == 0x3D:
            word()  # token type
            check(word() == 4 and word() == 0, "unmasked load")
            (ptr, i), active = get(), get()
            check(ptr is src and active == (i < count), "wrong input mask")
            token = object()
            regs.extend([ptr[i] if active else 0, token])
        elif op == 0x65:
            check(word() == (12 if src is not None else 4) and word() == 0, "unmasked store")
            (ptr, i), value, active = get(), get(), get()
            if src is not None:
                check(token is not None and get() is token, "lost dependency on load")
            check(ptr is out and active == (i < count), "wrong output mask")
            if active:
                check(ptr[i] is None, "multiple writers")
                ptr[i] = value
            regs.append(object())
        else:
            raise ValueError(f"unknown Tile IR opcode {op:#x}")


def execute(kernel, count, start=0, stride=1, src=None):
    out = [None] * count
    for block in range((count + 255) // 256):
        for lane in range(256):
            run_lane(kernel, block, lane, out, count, start, stride, src)
    check(None not in out, "incomplete Tile IR coverage")
    return out
