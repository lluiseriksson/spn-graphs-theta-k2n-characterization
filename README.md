# SPN Graphs: Positive-Edge Subdivision Reduction to a Single 8-Vertex Signed Graph, Extremal Theta-Graph Factorizations, and Explicit Integer Certificates

Companion formalization and exact-arithmetic verification repository for the paper by **Lluis Eriksson**.

## Contents

- `paper/main.tex` & `paper/main.pdf`: Complete manuscript (zero warnings/overfull boxes).
- `lean/SpnGraphs.lean` & `lean/AuditAxioms.lean`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly in `{propext, Quot.sound}`). Proves 16 audited theorems:
  - `M_int_symm`, `M_int_graph_T6`, `M_int_copositive`, `M_int_not_SPN` ($T_6$ integer witness)
  - `A_int_symm`, `A_int_graph_K25`, `A_int_copositive`, `A_int_not_SPN` ($K_{2,5}$ integer witness)
  - `rank1_negative_edge_subdivision_copositive`, `rank1_negative_edge_subdivision_not_SPN` (all-order pure-integer negative-edge subdivision lift)
  - `positive_edge_subdivision_copositive`, `positive_edge_subdivision_not_SPN` (all-order positive-edge subdivision reduction lemma)
  - `A10_symm`, `A10_signed_graph_H4`, `A10_copositive`, `A10_not_SPN` ($10 \times 10$ integer witness on $\mathcal{H}_4 = \Theta(1,3,3,3,3)_{(-,M,M,M,M)}$)
- `verify/verify_zero_float.py`: AST `(0, 0, 0)` zero-float exact-$\mathbb{Z}$/$\mathbb{Q}$ verifier for all integer witnesses, 3-cone SOS identities, $10 \times 10$ $\Theta(1,3,3,3,3)_{(-,M,M,M,M)}$ witness, Cauchy-Schwarz apex splitting, $P^2 = 2P$ orthogonal-projection factorizations ($k = 1, \dots, 5$), and Hildebrand $S(\theta)$ graph-isomorphism checks.
- `verify/hp_check.py`: 50-digit `mpmath` independent numerical verification (`HP_ALL_PASS`).
- `tests/test_spn_graphs.py`: Adversarial `pytest -W error` suite with negative controls.

## Reproducing All Checks

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build SpnGraphs && lake env lean AuditAxioms.lean
```
