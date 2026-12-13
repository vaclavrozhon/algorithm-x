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
At the repository owner's request, the current manuscript leaves the author
field and PDF author metadata blank. It credits GPT-6 in an opening footnote,
with human problem selection and editorial guidance. The contributor has
approved CC BY 4.0 for the planned manuscript deposit; a software license for
the Lean development has not been selected.

## Completed formalization, 18 November 2026

The extension adds concrete constant-factor accounting, exact cover counts
and the equality characterization, and the explicit unsatisfiable family.
Ten new Lean modules supplement the imported development. The root import
file, audit entry point, and verification script now include these conclusions.
The complete audit and exact source hashes are recorded in
`verification/2026-11-18-complete/`; the original payload hashes remain intact
as a historical record. The paper and formalization map have been updated to
state this completed scope.

## Verification and light language revision, 12 December 2026

A fresh build and audit of all 13 principal statements passed with the pinned
toolchain and dependencies. The 81 Lean source files are unchanged; exact
hashes and logs are in `verification/2026-12-12-recheck/`.

The manuscript received 12 local wording changes informed by Václav Rozhoň's
*Invitation to Local Algorithms* and *Simple and Sharp Analysis of k-means||*.
Mathematical expressions, theorem statements, figures, labels, and the proof
structure are unchanged. The revised 22-page PDF compiled without warnings
and was visually checked.

For Hexagon preparation, a versioned link to the Lean sources was added to
the formal-verification paragraph. The exact eight-file source ZIP passed
three runs of pdfLaTeX (TeX Live 2026), and all 22 pages of that PDF were
visually checked. The pdfLaTeX output is the final review PDF. Its hashes and
logs are in `verification/2026-12-12-hexagon/`.

The contributor authorized making this repository public and approved the
prepared submission metadata, while explicitly holding the Hexagon submission
for further personal review. No submission has been made.
