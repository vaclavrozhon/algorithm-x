# Provenance

The initial import was extracted from `algorithm-x-complete-2026-11-18.zip`,
supplied by the repository owner on 18 November 2026.

Archive SHA-256: `a4cbf2ebdc2449fcf17cb84f8ffda896bedfb8c205f51ef03b33e4f5b337daed`.

The clean Lean payload came from its nested `workspace/algorithm_x_lean.zip`.
All 82 payload hashes in `lean/SHA256SUMS.txt` matched after extraction.
The 71 Lean source files were imported unchanged. The original proof PDF
and its seven TeX sources came from `workspace/proof/`.

The initial manuscript is preserved at Git commit `2f96a4d`. It is the version
shown to the author for comments, including its stronger informal claims.
A local build and axiom audit were repeated from fresh project dependencies;
the dated records are in `verification/2026-11-18-macos/`. Compilation of the
unchanged manuscript also succeeded with the Codex desktop LaTeX compiler.

The full transfer archive and private correspondence remain outside this
repository. No third-party book excerpts or PDFs are included here.
At the author's request, the current manuscript names Václav Rozhoň as author
and credits GPT-6 in an opening footnote, with problem selection and editorial
guidance attributed to the author. The distribution license remains unselected.

## Completed formalization, 18 November 2026

The extension adds concrete constant-factor accounting, exact cover counts
and the equality characterization, and the explicit unsatisfiable family.
Ten new Lean modules supplement the imported development. The root import
file, audit entry point, and verification script now include these conclusions.
The complete audit and exact source hashes are recorded in
`verification/2026-11-18-complete/`; the original payload hashes remain intact
as a historical record. The paper and formalization map have been updated to
state this completed scope.
