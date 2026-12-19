"""Small isolated process tree for the public memory accounting control."""

import mmap
import os
import sys


def descendant():
    region = None
    for phase, size in (("ready", 0), ("large", 64 << 20), ("release", 0), ("small", 8 << 20)):
        if sys.stdin.buffer.readline() != phase.encode() + b"\n":
            return 1
        if region is not None:
            region.close()
            region = None
        if size:
            region = mmap.mmap(-1, size, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS)
            for offset in range(0, size, mmap.PAGESIZE):
                region[offset] = 1
        print(phase, os.getppid(), os.getpid(), size, flush=True)
    if sys.stdin.buffer.read(1):
        return 1
    region.close()
    return 0


if __name__ == "__main__":
    child = os.fork()
    if not child:
        sys.exit(descendant())
    _, status = os.waitpid(child, 0)
    sys.exit(0 if status == 0 else 1)
