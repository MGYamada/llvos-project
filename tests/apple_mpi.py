"""Launch one MPICH world across Apple container VMs without a remote shell."""

from dataclasses import dataclass
from ipaddress import IPv4Address
from pathlib import Path
import shlex
import subprocess
import tempfile
import time

from support import check, run


MPI = Path("/opt/llvos/build/deps/mpi")
OFI = {"FI_PROVIDER": "tcp", "FI_TCP_IFACE": "eth0", "MPIR_CVAR_CH4_CMA_ENABLE": "0"}


@dataclass(frozen=True)
class Guest:
    name: str
    ip: str
    hostname: str
    boot: str


def execute(name, *args, limit=60):
    out, _ = run(["container", "exec", name, *args], limit=limit)
    return out.strip()


def identify(name):
    addresses = execute(name, "hostname", "-I").split()
    ipv4, = [str(IPv4Address(ip)) for ip in addresses if ":" not in ip]
    return Guest(name, ipv4, execute(name, "hostname"),
                 execute(name, "cat", "/proc/sys/kernel/random/boot_id"))


def proxy_command(line, index, leader):
    # Consume only Hydra's bootstrap preamble. The program's own output
    # must never be interpreted as a command, even if it has this prefix.
    tag, program, *args = shlex.split(line)
    check(tag == "HYDRA_LAUNCH:" and program == str(MPI / "bin/hydra_pmi_proxy"), line)
    check(args[-2:] == ["--proxy-id", str(index)], line)
    check(args.count("--control-port") == 1 and args[0] == "--control-port", line)
    address, port = args[1].rsplit(":", 1)
    check(address == leader.ip and 0 < int(port) < 65536, line)
    return [program, *args]


def launch(guests, slots, executable, env, workdir, limit=60, arguments=()):
    """Use Hydra's manual bootstrap. Bound the MPI job in each VM and on the host."""
    check(0 < len(slots) <= len(guests) and all(n > 0 for n in slots), slots)
    leader = guests[0]
    hosts = ",".join(f"{node.ip}:{n}" for node, n in zip(guests, slots))
    command = [MPI / "bin/mpiexec", "-launcher", "manual", "-localhost", leader.ip,
               "-iface", "eth0", "-hosts", hosts, "-n", sum(slots), "-wdir", workdir]
    for key, value in {**OFI, **env}.items():
        command.extend(["-genv", key, value])
    command.extend([executable, *arguments])

    jobs = []
    deadline = time.monotonic() + limit + 10
    with tempfile.TemporaryDirectory(prefix="llvos-hydra-") as tmp:
        output = Path(tmp) / "stdout"
        errors = Path(tmp) / "stderr"

        def start(guest, argv, dest):
            wrapped = ["container", "exec", guest.name, "timeout", "-k", "5", limit, *argv]
            jobs.append(subprocess.Popen(list(map(str, wrapped)), stdin=subprocess.DEVNULL,
                                         stdout=dest, stderr=err))

        with output.open("wb") as out, errors.open("ab") as err, output.open() as capture:
            try:
                start(leader, command, out)
                preamble = ""
                while "HYDRA_LAUNCH_END\n" not in preamble:
                    preamble += capture.read()
                    if "HYDRA_LAUNCH_END\n" in preamble:
                        break
                    if jobs[0].poll() is not None or time.monotonic() >= deadline:
                        raise RuntimeError(f"Hydra bootstrap failed\n{preamble}\n{errors.read_text()}")
                    time.sleep(0.02)
                lines = preamble.splitlines()
                check(len(lines) == len(slots) + 1 and lines[-1] == "HYDRA_LAUNCH_END", preamble)
                for index in range(len(slots)):
                    start(guests[index], proxy_command(lines[index], index, leader), err)
                codes = [job.wait(timeout=max(0, deadline - time.monotonic())) for job in jobs]
                return codes, capture.read(), errors.read_text()
            finally:
                for job in jobs:
                    if job.poll() is None:
                        job.kill()
                        job.wait()
