# Hexagon preparation

The destination is [Hexagon](https://hexagonmath.org/), a repository for
mathematics and theoretical computer science. Its
[submission information](https://hexagonmath.org/about) was checked on
18 November 2026.

Hexagon accepts TeX sources, with contributor ORCID identifiers and a selected
distribution license. It does not accept Lean code inside a submission;
formalization is linked separately. This repository keeps the manuscript and
the formal project together while allowing a TeX-only submission package.

The manuscript is titled *The Sharp Exponential Base of Algorithm X*, with
Václav Rozhoň as author. An opening footnote credits GPT-6 for the work, with
problem selection and editorial guidance by the author. This also respects
Hexagon's rule that an AI system is not a contributor.

Run `python3 scripts/package_hexagon.py` from the repository root to create
`dist/hexagon/algorithm-x-sources.zip`. The archive contains only the TeX
sources; the main file is `algorithm_x.tex`. Figures use TikZ and need no
external assets. The separately built PDF is `paper/algorithm_x.pdf`.

The opening section distinguishes the mathematical results from the current
Lean conclusions. Further formalization work is deferred until the author's
review of the exposition is complete; the existing Lean sources are unchanged.

No Hexagon submission has been made. At submission, the author still needs to
link an ORCID and choose the distribution license. A public formalization link
can be added separately; the current repository is private.

Do not upload the private source archive, correspondence, third-party papers,
or book excerpts as supplementary material.
