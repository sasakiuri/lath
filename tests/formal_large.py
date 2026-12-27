"""Keep the temporary Lake staging area small during large public proof builds."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Event

from tests.formal_reference import command
from tools.formal_projects import module_file, require


def collect_setups(path, pending):
    """Release only transient --setup inputs produced by this fresh build.

    Lake 4.34 writes a full transitive import map per module. Once Lean
    has exited and Lake has recorded the module trace, the setup file is
    no longer a build input. Preserve the object, trace, IR and sources.
    """
    build = path / ".lake/build"
    ir = build / "ir"
    for setup in ir.rglob("*.setup.json"):
        name = setup.relative_to(ir).as_posix().removesuffix(".setup.json")
        if name not in pending:
            continue
        base = build / "lib/lean" / name
        if not base.with_suffix(".trace").is_file() or not base.with_suffix(".olean").is_file():
            continue
        require(setup.resolve(strict=True) == setup and setup.is_file() and setup.stat().st_nlink == 1,
                "Foreign setup input")
        setup.unlink()
        pending.remove(name)


def build_fresh(project, path, env, log, output):
    """Run only inside the new source-only workspace after its input audit."""
    require(path.resolve(strict=True) == path and not (path / ".lake/build").exists()
            and not (path / ".lake/build").is_symlink(), "Stale build root")
    pending = {Path(module_file(m)).with_suffix("").as_posix() for m in project.import_roots}
    require(len(pending) == len(project.import_roots), "Duplicate project module")
    total = len(pending)
    stop = Event()

    def collect():
        shown = 0
        while not stop.wait(5):
            collect_setups(path, pending)
            done = total - len(pending)
            if done >= shown + 50:
                print("  completed module traces", done, "of", total, flush=True)
                shown = done

    with ThreadPoolExecutor(max_workers=1) as pool:
        guard = pool.submit(collect)
        try:
            result = command(path, env, project.build, log, output, timeout=86400)
        finally:
            stop.set()
            guard.result()
    collect_setups(path, pending)
    require(not pending, f"Missing module trace for {next(iter(pending), '')}")
    return result
