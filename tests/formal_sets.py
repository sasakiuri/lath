"""Check the public set examples on the local Lean 4.19 and Mathlib pins."""

from functools import partial
import json
import os

from tests import formal_functions
from tests.formal_proofs import lean_env
from tests.formal_reference import ROOT
from tests.formal_scalars import command
from tools.formal_projects import require


LIBRARY = "Mathlib.Data.Set.Image"
preview = partial(formal_functions.preview, library=LIBRARY)
recover = partial(formal_functions.recover, library=LIBRARY)


def environment():
    packages = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    revisions = {item["name"]: item["rev"] for item in packages}
    require(len(revisions) == len(packages) and
            revisions.get("mathlib") == "c44e0c8ee63ca166450922a373c7409c5d26b00b",
            "Changed Mathlib lock")
    for name, revision in revisions.items():
        root = ROOT / ".lake/packages" / name
        require(command(["git", "-C", root, "rev-parse", "HEAD"]).decode().strip() == revision,
                f"Wrong project dependency {name}")
    env = lean_env(ROOT, dict(os.environ))
    # Import only external dependencies and the pin, never an earlier example.
    paths = env["LEAN_PATH"].split(os.pathsep)
    paths.remove(str(ROOT / ".lake/build/lib/lean"))
    env.update(LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    return env
