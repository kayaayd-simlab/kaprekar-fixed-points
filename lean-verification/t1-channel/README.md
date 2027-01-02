# Kaprekar fixed-point bases with one zero gap (t=1)

Formal proof bundle for Unsolved Science issue #2102. This archival version targets **Lean 4.19.0 / Mathlib v4.19.0**. It uses standard Lean kernel checking, no `sorry`, `admit`, custom axioms, or `native_decide`. External mathematical review is separate from Lean verification.

## Main statements

In `Fixed.lean`, `baseSet m` is the set of bases admitting a legal fixed point of length 2m+2, with m positive gaps and a last zero gap. Its definition is in terms of actual positional integer values, descending/ascending order, and digit permutations. `fixed_iff_borrow` proves equivalence to the borrowed-digit representation.

* `allDescriptions_iff`: for every m≥1, the base set is an effectively computed finite union of progressions (start, increment); increment 0 represents a singleton. The generic algorithm encodes inequalities with nonnegative slack variables and decides projections by a finite carry automaton. It handles arbitrary parameter dimension; no extrapolation from finite bases.
* `elementary_family`: for every positive r,c, base (r+1)c lies in baseSet(2r), i.e. length 4r+2.
* `t1_6, t1_8, t1_10, t1_12, t1_14, t1_16`: exact finite and unbounded base classes for these six lengths. `no_eventual_divisor12` and `no_eventual_single_divisor` show that the one-divisor model fails at lengths 12 and 16.

The finite upper-bound proofs use sparse linear combination certificates covering every compact weak-order cell. Each certificate is checked **inside Lean**; Python is an untrusted certificate generator. Witnesses are symbolic affine families, with actual digit semantics verified. There are 31,180 labelled order cells in total (12+60+280+1,260+5,544+24,024). The finite small-base census uses structural insertion sorting.

## Reproduction

Install Lean 4.19.0 and clone Mathlib at tag v4.19.0. In that checkout, run `lake exe cache get Mathlib`. Ensure the Lean 4.19.0 executable and Lake are on PATH.

Run the following from the extracted bundle. The compact public archive omits only the generated certificate data and modules; `generate.sh` reconstructs them exactly. The full ZIP includes the generated source already.

```bash
./generate.sh
MATHLIB_DIR=/absolute/path/to/mathlib JOBS=4 python3 portable_build.py
```

All files are compiled from source in import dependency order, with logs under logs/. On machines with limited RAM, reduce JOBS to avoid memory pressure; the largest set of certificates can take several minutes or longer.

Optional independent non-Lean diagnostics (not substitutes for the proof):

```bash
g++ -O3 -std=c++17 brute_t1.cpp -o brute_t1
./brute_t1
python3 review12.py # SymPy, independently re-solves the length-12 cells
```
