# Supplement to Two conditioning limits for the FK-Ising incipient infinite cluster

This is a partial Lean 4 verification and a set of small exact controls. The paper is self-contained relative to its cited inputs. The supplementary files do not establish its full theorems.

## Machine-checked implications

| Source | Scope |
|---|---|
| [Explore](lean/Explore.lean) | Finite partition into first matches. A deletion implies a separate hitting cluster. The survival union bound takes the two-cluster comparison as input. Also contains a wired-limit sandwich. |
| [Visit](lean/Visit.lean) | Nonnegative covariance blocks, weighted cross moments, the separated-scales contradiction and identification with bounded diagonal. |
| [Window](lean/Window.lean) | Translated finite sums, second-moment estimates, fixed shifts and a cube comparison for fixed coupling. |
| [Assembly](lean/Assembly.lean) | The preceding untruncated inequalities imply the exclusion of directional excess and removal of the visit bias under explicit moment and limiting-ratio hypotheses. Also proves cancellation of the common positive void factor. |
| [IIC](lean/IIC.lean) | The plane and cube implications in the fixed-coupling untruncated case. The new `ordered_diagonal` proves passage from joint shell convergence to the percolation ratio for any fixed test when the relative probability error tends to zero. |
| [Common](lean/Common.lean) | The first contact with a set is preceded by a path of shared edges. A path gives a parity mask. Toggling injects the allowed colourings into the switched class, even with copies forbidden to the first colour. A weighted finite sum, mixture bound and aggregation of two prefix inequalities are checked. |
| [Tail](lean/Tail.lean) | The envelope from a strict directional comparison, polynomial growth, existence of record radii, dyadic estimates, normalization, selection of large radii with small loss and the algebra for the retained second moment. |
| [Trim](lean/Trim.lean) | Both conclusions of the averaging criterion at the level of limiting moments. The radii and diagonal constant may depend on the loss tolerance. The proof centers at one and allows the truncated mean to be smaller than one. |

## Where the checked proof stops

The 58 reports comprise the original 31 declarations and 27 additional ones. A report for a supporting lemma counts once. The number gives no percentage of the paper. A verified implication is meaningful even when its application still requires mathematical work.

* For example, `Common.Network.first_contact` proves the geometric step with a general relation on vertices. `Common.Network.vacuum_bound` proves the colouring count for a fixed total with a boundary homomorphism taking edge copies to their endpoint parities. `Common.totals` allows finite truncations. The graph of labelled copies, its factorial weights, the countable sum over all totals and the identification with normalized spin correlations are connected in the paper. There is no Lean definition here of the full FK or random-current probability law.
* `Common.prefixes` takes the two prefix mass bounds and continuation estimate as input. The ordered exploration and its conditional law on the residual graph are proved on paper. The separate exact enumerations below test this application.
* `Tail.discarded` uses a finite shell budget and convergence of normalized losses, and proves the choice of a fixed cutoff followed by arbitrarily large records at any prescribed tolerance. Its scale restriction is $R\ge2L$. In the lattice proof one chooses records beyond the further threshold $2\sqrt d\,L$. The pointwise correlation input, geometry, localization and mapping of the paper's near, middle and outer sums to these hypotheses remain on paper.
* `Trim.identify` assumes that for every tolerance there are admissible limiting second moments, small test error and a block inequality. The block is the Cauchy–Schwarz inequality for sums of $V_i-1$ against $F$. It concludes equality of the two test values. The visit estimates and probability limits needed to supply such data, the full target argument and the one-end and capacity results do not have end-to-end Lean proofs.

## Reproduction

The [build log](lean/build.log) records the clean, direct Lean 4.29.0 replay, using locally installed Mathlib at commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. The [reports](lean/axioms.txt) for [all declarations](lean/Audit.lean) use at most propext, Classical.choice and Quot.sound. No project axioms or admitted proofs are used. With Lean and those compiled dependencies on the search path run `sh replay.sh` inside `lean`. For the portable Lake setup the supplied manifest and toolchain pin the dependencies. Use `lake exe cache get`, `lake build` and `lake env lean -DwarningAsError=true Audit.lean`. A fresh network installation was not tested.

Run `python3 explore.py`, `python3 switch.py`, `python3 backbone.py` and `python3 residual.py` from `checks` with Python 3.10 or later. These use only the standard library. The [exploration test](checks/explore.py) enumerates FK edge subsets of a cube. The [switching test](checks/switch.py) is an additional four-cycle normalization check. The [backbone test](checks/backbone.py) checks (19), (20) and the finite estimate inside (21) with the actual neighbour sum, on a six-site graph. Conditional on even parities in both colours the extra support probability is $1-\operatorname{sech}^2 K$. The check includes it. The [residual graph test](checks/residual.py) checks 214 conditional parity laws and 4,434 ordered first-arrival inequalities under vertex deletion and three edge orders. It includes revisits, skipped edges and disconnected targets. Logs accompany each test. No finite test certifies the infinite-volume assertions.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.
