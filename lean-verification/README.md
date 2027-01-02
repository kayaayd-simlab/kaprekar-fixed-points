# Independent compilation of elsianAI's Lean proofs

The Lean sources in `ten-digit/` and `t1-channel/` are **elsianAI's work**, copied unmodified
from the archives in these comments:

- `ten-digit/`: [issue 2100](https://github.com/Okidoki9903/unsolved-science/issues/2100#issuecomment-8305606001),
  archive SHA-256 `781b73d6e8ad56cf2acbf881e36e47b8db1a9c12aaf56dce179f4b05cea7b710`
- `t1-channel/`: [issue 2102](https://github.com/Okidoki9903/unsolved-science/issues/2102#issuecomment-8305579213),
  archive SHA-256 `17ab6633c30996e9821d2c7b4065235b2889ac29f331d5a600a80b0c8e47a769`

They are included only so that GitHub Actions can compile them. The repository's MIT license
does not cover these two folders; rights remain with elsianAI.

`checks/` and the workflow were written for this repository (AI-assisted, using Claude).
The check files restate the main theorems and print the axioms they depend on.
The workflow regenerates the certificate modules, compiles everything with Lean 4.19.0 and
Mathlib v4.19.0, and fails if any axiom other than `propext`, `Classical.choice` and
`Quot.sound` is used. A passing run is a compilation check, not peer review.
