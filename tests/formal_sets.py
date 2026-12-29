"""Check the public set examples on the local Lean 4.19 and Mathlib pins."""

from functools import partial

from tests import formal_functions
from tests.formal_functions import mathlib_environment as environment


LIBRARY = "Mathlib.Data.Set.Image"
preview = partial(formal_functions.preview, library=LIBRARY)
recover = partial(formal_functions.recover, library=LIBRARY)
