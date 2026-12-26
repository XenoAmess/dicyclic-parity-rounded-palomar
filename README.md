# Exact lower bounds in billionths

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

All 33 floors, ceilings and lower differences at truncation six and the minimum of the unabridged table.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Rounded0

[Dicyclic.Rounded.row00](Solution.lean#L381), [Dicyclic.Rounded.row08](Solution.lean#L382), [Dicyclic.Rounded.row16](Solution.lean#L383), [Dicyclic.Rounded.row24](Solution.lean#L384), [Dicyclic.Rounded.row32](Solution.lean#L385)

### Rounded1

[Dicyclic.Rounded.row01](Solution.lean#L397), [Dicyclic.Rounded.row09](Solution.lean#L398), [Dicyclic.Rounded.row17](Solution.lean#L399), [Dicyclic.Rounded.row25](Solution.lean#L400)

### Rounded2

[Dicyclic.Rounded.row02](Solution.lean#L412), [Dicyclic.Rounded.row10](Solution.lean#L413), [Dicyclic.Rounded.row18](Solution.lean#L414), [Dicyclic.Rounded.row26](Solution.lean#L415)

### Rounded3

[Dicyclic.Rounded.row03](Solution.lean#L427), [Dicyclic.Rounded.row11](Solution.lean#L428), [Dicyclic.Rounded.row19](Solution.lean#L429), [Dicyclic.Rounded.row27](Solution.lean#L430)

### Rounded4

[Dicyclic.Rounded.row04](Solution.lean#L442), [Dicyclic.Rounded.row12](Solution.lean#L443), [Dicyclic.Rounded.row20](Solution.lean#L444), [Dicyclic.Rounded.row28](Solution.lean#L445)

### Rounded5

[Dicyclic.Rounded.row05](Solution.lean#L457), [Dicyclic.Rounded.row13](Solution.lean#L458), [Dicyclic.Rounded.row21](Solution.lean#L459), [Dicyclic.Rounded.row29](Solution.lean#L460)

### Rounded6

[Dicyclic.Rounded.row06](Solution.lean#L472), [Dicyclic.Rounded.row14](Solution.lean#L473), [Dicyclic.Rounded.row22](Solution.lean#L474), [Dicyclic.Rounded.row30](Solution.lean#L475)

### Rounded7

[Dicyclic.Rounded.row07](Solution.lean#L487), [Dicyclic.Rounded.row15](Solution.lean#L488), [Dicyclic.Rounded.row23](Solution.lean#L489), [Dicyclic.Rounded.row31](Solution.lean#L490)

### Rounded

[Dicyclic.Rounded.entire](Solution.lean#L502), [Dicyclic.Rounded.extent](Solution.lean#L540), [Dicyclic.Rounded.minimum](Solution.lean#L544), [Dicyclic.Rounded.displayed](Solution.lean#L546)
