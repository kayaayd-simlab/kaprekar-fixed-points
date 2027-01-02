# Exact ten-digit Kaprekar base classification

Formal proof of the candidate result in Unsolved Science #2100, Lean 4.19.0 / Mathlib v4.19.0, with actual nonzero fixed-point semantics (`fixedTen`, `baseTen`, `baseTen_iff`) and completeness over every positive-gap count.

The final theorem `Kaprekar.ten_classification` states exactly that b≥2 and either b∈{2,4,8,16} or one of the following residue classes applies:

| modulus | residues |
|---|---|
|3|0|
|15|10|
|21|13|
|31|18,19,24|
|33|26|
|35|6|
|45|26|
|51|28,31|

The proof checks all 1,614 compact order cells. Positive-gap counts 1 through 5 are treated uniformly, with central zero-gap borrow digits handled explicitly. Sparse exact certificates prove contradictions, small-base bounds, residue-family conclusions, or bounded intervals with modular restrictions. The checker, including the integer arithmetic soundness bridge and completeness of the compact cells, is itself proved within Lean. It verifies all 11 affine witnesses and four finite exceptions, plus population-exhaustive exclusion of base 5. No finite-base extrapolation is used.

## Reproduce

Install Lean 4.19.0 and clone Mathlib at tag v4.19.0. In that checkout run `lake exe cache get Mathlib`. Ensure Lean 4.19.0 and Lake are on PATH.

Run from the extracted archive (the public compact archive omits only generated census modules and certificate JSON; the full ZIP includes both):

```bash
./generate.sh
MATHLIB_DIR=/absolute/path/to/mathlib JOBS=4 python3 portable_build.py
```

This compiles every source file in import dependency order without using native_decide, sorry, admit, or custom axioms. The untrusted Python generator is fully separated from the Lean kernel certificates. The 26 regenerated files (including 5 certificate JSON, 20 census modules, one witness module) were byte-identical to the checked files.

Optional independent diagnostics, not the proof:

```bash
g++ -O3 -std=c++17 ten_brute.cpp -o ten_brute
./ten_brute
python3 ten_audit.py
python3 ten_classify.py 5
python3 ten_independent_review.py  # SymPy
```

External mathematical review and the upstream project's own CI are separate from this local pinned Lean verification.
