# oracle

> Thirty-five verified theorems. Zero physical claims. One honest discrepancy.

A small, playful formalization repository in **pure core Lean 4.36.0** (no Mathlib):
the F-series of a personal research notebook — twenty-two formulas once catalogued,
sorted, and mostly left alone — now given exact, machine-checked statements.

The mathematics is classical; the packaging is new.

## What is here

Two Lean files, 35 theorems total, zero `sorry`:

| File | Content | Theorems |
|---|---|---|
| `T0pi_axion.lean` | F15: topological coupling term ε^{μνρσ}∂_νφ·F_ρσ — algebraic skeleton | 20 |
| `T0pi_meihua.lean` | F16–F22: a plum-blossom divination algorithm, as pure mathematics | 15 |

### F16–F22, the divination algorithm

A deterministic hexagram-casting procedure, formalized with no mystical or
physical content — just the arithmetic:

- **F16** upper trigram = (year + month + day) mod 8, remainder 0 taken as 8
- **F17** lower trigram = (year + month + day + hour) mod 8, same convention
- **F18** moving line = (year + month + day + hour) mod 6, remainder 0 taken as 6
- **F19** mutual hexagram takes lines 2–4 and 3–5; the changed hexagram flips
  the moving line's yin/yang
- **F20** a distance formula: D ≈ 2 + 1 + 3 + 4 − 0.76
- **F21** another distance formula: D = ((2+5) × 3) / (1+6) × 1.2 − 0.2 = 3.4 light-years
- **F22** scale convention: 1 SL ≡ 1 light-year

What is proved about them:

- value-range theorems (trigram numbers in 1–8, moving line in 1–6)
- determinism: identical inputs give identical outputs — no randomness anywhere
- the mutual hexagram depends only on lines 2–5 of the original
- the changed hexagram is an involution (flip twice, return home) and changes
  exactly one line — precisely when that line is the moving line
- F21 evaluates to exactly 17/5, matching the notebook's recorded 3.4
- F20 evaluates to exactly 231/25 = 9.24, which does **not** match the
  notebook's recorded 4.24 — see below

### The honest discrepancy

The notebook records F20 as

> D ≈ 2 + 1 + 3 + 4 − 0.76 = 4.24 SL

The summands evaluate to 9.24, not 4.24. Both facts are formalized
(`f20_value`, `f20_archive_mismatch`); the mismatch is left standing rather
than papered over. Theorems about what a source says are not theorems about
the world — and here the source disagrees with itself.

## What is not claimed

- No physical claim of any kind. F1–F8, F12, F15 are physical *hypotheses*
  that never passed a falsifiability gate; they are kept as material, and only
  F15's algebraic skeleton is formalized.
- F9–F11, F13, F14 (gravitational-potential and jet formulas in the same
  notebook) are not formalized at all; their recorded defect is provenance,
  not provability.
- The divination algorithm F16–F22 is formalized as *deterministic arithmetic*.
  Casting hexagrams by modular arithmetic predicts nothing. The theorems are
  about the algorithm, not the future.

## Verification

- Lean 4.36.0, pure core, no Mathlib, no external dependencies.
- `lean T0pi_axion.lean` and `lean T0pi_meihua.lean` compile clean.
- Axiom audit (`#print axioms` on all 35 theorems): every theorem depends only
  on `{propext, Quot.sound, Classical.choice}`; two determinism theorems and
  the scale identity depend on no axioms at all.
- Independent recomputation (exact rational arithmetic, separate toolchain)
  agrees with both evaluated theorems, including the F20 mismatch.
- Known limitation: `lake check --paranoid` was not run (sandbox lacks
  bubblewrap); kernel checking by `lean` itself is the trust basis here.

## Cold humor corner

- The oracle is fully deterministic. It has never been wrong twice about the
  same input.
- F20 is the rare formula that refutes its own record. We kept the refutation;
  the record can fend for itself.
- Seven hexagrams, thirty-five theorems, zero fortunes told.

## License

MIT


License: MIT. To cite, see CITATION.cff (the "Cite this repository" button).
