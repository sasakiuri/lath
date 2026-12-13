.PHONY: check test lean pilot mathlib

check: test lean pilot

test:
	python3 -m unittest discover -v

lean: mathlib
	python3 -m unittest -v tests.lean_integration tests.lean_reasons

pilot: mathlib
	python3 -m benchmarks benchmarks/pilot.json

mathlib:
	lake build Mathlib.Data.Real.Basic
