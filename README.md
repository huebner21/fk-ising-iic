# Two conditioning limits for the FK-Ising incipient infinite cluster

**K. Hübner** · [ORCID 0009-0001-6425-9527](https://orcid.org/0009-0001-6425-9527)

[Paper (PDF)](paper/FK-IIC.pdf) · [LaTeX source](paper/main.tex) · [Partial Lean formalization](Supplement/lean) · [Exact finite checks](Supplement/checks) · [Scope and reproduction guide](Supplement/README.md)

## Result

The paper studies the local law of nearest-neighbour FK-Ising on $\mathbb{Z}^d$, $d\ge 3$, when the origin is conditioned to connect to a distant boundary or to infinity. These are the two questions posed in [Panis, §1.4.1, Open Problems 1 and 2](https://arxiv.org/pdf/2406.15243v2#page=7).

Theorem 1 treats the boundary distance and the approach to criticality jointly. It also gives the limit under conditioning on percolation from above. Theorem 2 allows a bounded number of receding half-spaces. The proof uses ordered cluster exploration and averages of visits by random currents. In dimensions above four, the proof bounds the loss from retaining only visits close to an explored trail.

## Reading and checking the argument

The [supplement](Supplement/README.md) explains the scope and assumptions of the 58 checked Lean declarations. These include finite switching, first contact, selected radii and truncated averaging. The application to the FK and random-current measures and the complete convergence theorems are proved on paper. The four finite calculations use Python's standard library.

The LaTeX source contains its bibliography. To build the paper, run `pdflatex -no-shell-escape main.tex` three times in `paper/`. The Lean sources pin Lean and Mathlib in `Supplement/lean/`. See [the reproduction instructions](Supplement/README.md#reproduction) and [the axiom reports](Supplement/lean/axioms.txt).

## Authorship and disclosure

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
