"""CPU-only admission, address projections and synthetic event replay."""

from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


def actions(plan, kind):
    return [s for s in plan["steps"] if s["kind"] == kind]


def trace(plan):
    return dict(plan=plan, receipts=[
        dict(step=s["step"], receipt=dict(stamp=event, recorded=True, completed=True,
                                          visible=True, mpiComplete=True))
        for s in actions(plan, "wait") for event in s["events"]])


def main(tools, llvm, mpi):
    cli = tools / "llvos"
    example = ROOT / "examples/device.llo"
    split = ROOT / "examples/device-split.llo"
    flag = "--llvos-arg=N=513"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        def call(*args, **kw):
            return run(args, cwd=d, env=kw.pop("env", env), **kw)

        def plan(src, size, rank, *args, **kw):
            result, _ = call(cli, "--emit-device-plan", src, size, rank, *args, **kw)
            p = json.loads(result)
            check((p["size"], p["rank"], p["mode"], p["groupWidth"]) == (size, rank, "offline", 256), p)
            return p

        def replay(t, reason=None, src=split, size=2, rank=0, flags=(flag,), **kw):
            path = d / "events.json"
            path.write_text(json.dumps(t))
            out, err = call(cli, "--check-device-trace", src, size, rank, path, *flags,
                            success=reason is None, **kw)
            check(reason in err if reason else "offline device trace accepted" in out, (reason, out, err))

        for n, size in ((1, 3), (256, 1), (513, 2), (769, 3)):
            arg = f"--llvos-arg=N={n}"
            covered = []
            starts = []
            for rank in range(size):
                p = plan(example, size, rank, arg)
                check(not p["referencePath"], p)
                write, read = actions(p, "launch")
                check(len(write["calls"]) == len(read["calls"]) == int(rank < n), p)
                for first, second in zip(write["calls"], read["calls"]):
                    a, (b, c) = first["loans"][0], second["loans"]
                    check(a["right"] == b["right"] == "write" and c["right"] == "read", p)
                    check(a == dict(c, right="write") and a["region"] != b["region"], p)
                    start, count = first["first"], first["scalars"]["count"]
                    check(first["scalars"] == dict(count=count, start=start, stride=1), first)
                    check(a["firstByte"] == start*8 and a["bytes"] == count*8 and a["packedByte"] == 0, a)
                    check(first["groups"] == (count+255)//256 and first["inactive"] == -count % 256, first)
                    covered.extend(range(start, start+count))
                    starts.append(start)
                replay(trace(p), src=example, size=size, rank=rank, flags=(arg,))
            check(covered == list(range(n)) and starts == sorted(set(starts)), covered)

        # Multiple non-adjacent fragments of the same rank use distinct
        # packed addresses and separate events for one logical ticket.
        placed = dict(env, LLVOS_PLACEMENT="0,1,0")
        p = plan(example, 3, 0, flag, env=placed)
        a, b = actions(p, "launch")[0]["calls"]
        check((a["first"], b["first"], b["loans"][0]["packedByte"]) == (0, 342, 171*8), (a, b))
        check(a["event"]["ticket"] == b["event"]["ticket"] and a["event"]["event"] != b["event"]["event"], p)
        replay(trace(p), src=example, size=3, env=placed)
        replay(trace(p), "differs", src=example, size=3)

        # Computed inputs come from checked reference execution. In
        # particular, the placeholder zero from the static CFG is not a fill.
        params = ROOT / "examples/parameters.llo"
        args = [f"--llvos-arg={value}" for value in ("N=5", "M=3", "seed=7", "enabled=true")]
        p = plan(params, 2, 0, *args)
        check(p["referencePath"] and actions(p, "launch")[0]["calls"][0]["scalars"]["start"] == 7, p)
        replay(trace(p), src=params, flags=args[::-1])

        # Admit all blocks before evaluation. The oversized allocation
        # is deliberately on an untaken edge, even if admission regresses.
        branch = d / "branch.llo"
        branch.write_text("""llo 1
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot(i64 %N, i1 %run) {
entry:
  br i1 %run, label %work, label %done
work:
  %big = alloc i64 %N across all
  %a = launch @fill.each(%big, 1)
  wait %a
  release %big
  br label %done
done:
  ret void
}
""")
        idle = plan(branch, 1, 0, "--llvos-arg=N=8", "--llvos-arg=run=false")
        check(not idle["steps"] and len(idle["kernels"]) == 1, idle)
        large = [f"--llvos-arg=N={1 << 39}", "--llvos-arg=run=false"]
        _, err = call(cli, "--emit-device-plan", branch, 1, 0, *large,
                      env=dict(env, LLVOS_HOST_LIMIT_BYTES="8"), success=False)
        check("limit is 8" in err, err)
        _, err = call(cli, "--emit-device-plan", branch, 1, 0, *large, success=False)
        check("grid limit" in err, err)

        bc = d / "split.bc"
        call(tools / "llvos-opt", "-O2", split, "-o", bc)
        p = plan(split, 2, 0, flag)
        check(p == plan(bc, 2, 0, flag), "source and bitcode must agree")
        a, b = actions(p, "launch")
        wait_b, wait_a = actions(p, "wait")
        check(b["ticket"] == wait_b["ticket"] and a["ticket"] == wait_a["ticket"], p)
        check(wait_b["step"] < p["windows"][0]["opened"] < wait_a["step"] < p["windows"][1]["opened"], p)
        for n, pieces in ((513, [3, 3]), (515, [4, 2])):
            arg = f"--llvos-arg=N={n}"
            active = plan(split, 2, 0, arg)
            handle = active["windows"][1]["handle"]
            moves = [t for t in active["transfers"] if t["handle"] == handle]
            check([t["count"] for t in moves] == pieces and [t["route"] for t in moves] == ["local", "messages"], moves)
            ref = rows(call(cli, "--run-ref", split, 2, arg)[0])
            check([v for _, v in ref[0, 0]] == [768, 1292], ref)
            capture = d / str(n)
            capture.mkdir()
            cfg = dict(env, **{f"LLVOS_{t}_TRACE": str(capture) for t in ("WINDOW", "PROTOCOL", "LIFETIME")})
            out, _ = call(mpi, "-n", 2, tools / "llvos-lli", "--llvos-backend=cpu", "--llvos-broadcast", arg, bc,
                          env=cfg)
            check(rows(out) == ref, (out, ref))
            call(cli, "--check-traces", bc, 2, capture, arg, "--lifetime")

        replay(trace(p), src=bc)
        for field in ["ticket", "region", "generation", "event", "rank", "deviceSlot", "context", "stream"]:
            t = trace(p)
            stamp = t["receipts"][0]["receipt"]["stamp"]
            t["receipts"][0]["receipt"]["stamp"] = dict(stamp, **{field: stamp[field]+1})
            replay(t, "stale or incomplete")
        for state in ("recorded", "completed", "visible", "mpiComplete"):
            t = trace(p)
            t["receipts"][1]["receipt"][state] = False
            replay(t, "stale or incomplete")
        t = trace(p)
        t["receipts"][0]["step"] -= 1
        replay(t, "wait step")
        t = trace(p)
        t["receipts"][1]["receipt"] = t["receipts"][0]["receipt"]
        replay(t, "stale or incomplete")
        t["receipts"].pop()
        replay(t, "expected 2 device completions")
        t = trace(p)
        t["receipts"].append(t["receipts"][0])
        replay(t, "expected 2 device completions")
        t = deepcopy(trace(p))
        steps = t["plan"]["steps"]
        steps.insert(2, steps.pop())  # buffer release before either join
        replay(t, "differs")
        replay(trace(p), "differs", flags=("--llvos-arg=N=515",))
        bad = d / "early.llo"
        bad.write_text(split.read_text().replace("read %right", "read %left"))
        _, err = call(cli, "--emit-device-plan", bad, 2, 0, flag, success=False)
        check("conflicts with %a" in err and "wait %a" in err, err)
        for name, value in [("LLVOS_HOST_LIMIT_BYTES", "8"), ("LLVOS_WINDOW_DISABLE", "messages")]:
            _, err = call(cli, "--emit-device-plan", split, 2, 0, flag, env=dict(env, **{name: value}), success=False)
            check("limit" in err or "route" in err or "messages" in err, err)
        _, err = call(cli, "--emit-device-plan", example, 1, 0,
                      f"--llvos-arg=N={1 << 39}", success=False)
        check("grid limit" in err, err)


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
