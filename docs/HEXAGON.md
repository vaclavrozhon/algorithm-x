# Hexagon submission

The [current submission requirements](https://hexagonmath.org/about) were
checked on 12 December 2026. Hexagon accepts pdfLaTeX sources and identifies
human contributors through ORCID. Lean code is linked separately.

## Files

- Upload `dist/hexagon/algorithm-x-sources.zip` (eight TeX files).
- Select `algorithm_x.tex` as the main file and pdfLaTeX as the compiler.
- The matching review PDF is `dist/hexagon/algorithm_x.pdf`.
- Copy the prepared fields from [HEXAGON-METADATA.txt](HEXAGON-METADATA.txt).

The source ZIP contains the manuscript and its native TikZ figures. It contains
no Lean code, book excerpts, third-party PDFs, private correspondence, or build
files. Run `python3 scripts/package_hexagon.py` to rebuild it from `paper/`.

The exact upload ZIP was extracted into an otherwise empty directory and
compiled with pdfTeX 1.40.29 (TeX Live 2026). Three pdfLaTeX passes succeeded,
producing 22 pages with no undefined references or overfull/underfull boxes.
All pages were visually checked. The verification records are in
`verification/2026-12-12-hexagon/`.

## Attribution and formalization

The manuscript intentionally leaves its author field and PDF author metadata
blank. Its opening footnote credits GPT-6, with human problem selection and
editorial guidance. The human contributor in Hexagon's metadata is separate
from the manuscript's author field; AI is disclosed under tools and provenance.

The manuscript links to a versioned Lean source tree. The full Lean build and
audit of 13 principal statements passed on 12 December 2026; see
`verification/2026-12-12-recheck/` and [the formalization map](FORMALIZATION.md).
The sources establish the constant-factor main theorem, the nth-root limit,
the cover bound and equality cases, and the explicit unsatisfiable family.

## Submission status

The material is prepared for the contributor's final review. No Hexagon
submission has been made, and submission is explicitly on hold.

On 12 December 2026 the contributor authorized making the repository public
and approved the prepared metadata: Václav Rozhoň, ORCID
`0000-0002-9646-8446`, CC BY 4.0, primarily AI-generated text, and some parts
checked and understood by a human. The contributor will review the paper
before giving any instruction to submit it.
