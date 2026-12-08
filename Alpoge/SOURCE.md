The `.lean` files in this folder are not part of this repository. `fetch-alpoge.sh` downloads them from alpo.ge/statements_only.tar.gz (released 7 December 2026, SHA-256 8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796) and checks each file against SHA256SUMS; if that fails, it uses the copy at github.com/jconorgrogan/statements_only, commit 78e5d15b86d2307097d43735db2698c6f052e600, with the same check.
They state results claimed by L. Alpöge; the proofs were not released with them.
All rights in these files stay with their author.

Lean's module system is required for this repository, so `fetch-alpoge.sh` writes each `.lean` file with `module`,
`public import Mathlib` and `@[expose] public section` in place of `import Mathlib`; the rest of the
file is unchanged. SHA256SUMS lists the released bytes. To check a file:
`{ printf 'import Mathlib\n\n'; tail -n +7 Alpoge/<file>.lean; } | shasum -a 256`.
