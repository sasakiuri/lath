.PHONY: check test lean pilot completion mathlib

check: test lean pilot completion

test:
	python3 -m unittest discover -v

lean: mathlib
	python3 -m unittest -v tests.lean_integration tests.lean_reasons tests.lean_semantic
	python3 -m tests.test_algebra --lean
	python3 -m tests.test_normalize --lean
	python3 -m tests.test_completion_lean --lean

pilot: mathlib
	python3 -m benchmarks benchmarks/pilot.json

completion: mathlib
	python3 -m benchmarks.completion

mathlib:
	lake build Mathlib.Data.Real.Basic

.PHONY: backend worker-test

backend:
	lake build Mathlib.Data.Real.Basic LathBackend

worker-test: backend
	python3 -m unittest -v tests.lean_worker
