The files in this folder are copied byte for byte from alpo.ge/statements_only.tar.gz (released 7 December 2026, SHA-256 8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796).
They state results claimed by L. Alpöge; the proofs were not released with them.
All rights in these files stay with their author.

Lean's module system is required for this repository, so each `.lean` file here starts with `module`,
`public import Mathlib` and `@[expose] public section` in place of `import Mathlib`; the rest of the
file is unchanged. SHA256SUMS lists the released bytes. To check a file:
`{ printf 'import Mathlib\n\n'; tail -n +7 Alpoge/<file>.lean; } | shasum -a 256`.
