# Problem 1172 (ordinal partition relations and GCH): partial result

All five printed answers were first obtained by others: (1) true, Erdős–Rado 1956; (2) and (3) true, tokengr1nder in Lean,
November 2026, and again in lefttosolve2/open-math-agents, December 2026; (4) consistent relative to a huge cardinal, Laver
1982 and Foreman–Hajnal 2003; (5) no, DotCSV, December 2026. PROOF.md, section 0, has the details and links.

New here, as far as we could find:

* an extension theorem (one to two pages) that gives part 2 in the stronger form ω₃ → (ω₂+μ, ω₂+ν)² for all μ < ω₂ and
  ν < ω₁ under GCH, and part 3 from a theorem of Baumgartner, Hajnal and Todorčević. tokengr1nder had proved a special case
  of it, enough for part 3;
* a generalisation of DotCSV's theorem to all infinite τ with 2^τ = τ⁺ and to τ colours.

Not answered: the 1993 question behind part 1, ω₃ → (ω₂+2)²_ω under GCH. We know of no answer to it.

* `PROOF.md`: statements, full proofs, sources.
* `lean/`: Lean 4 development (Lean 4.35.0-rc2, Mathlib 065356127b1d). Read `lean/T1172/Statement.lean` first; the only
  definition needed to understand it is `Arrow` in `lean/T1172/Basic.lean`. `lean/T1172/BHT/` belongs to the appendix of
  PROOF.md. `lean/T1172/FormalConjectures.lean` derives the statements of the project Formal Conjectures; it contains two
  definitions copied from there (Apache License 2.0, see the note in the file).
* `run_all.sh`: builds the development from source, checks for `sorry` and for unexpected axioms, replays the modules
  with `leanchecker` and, if available, checks the final theorems with a second kernel (nanoda). It needs `lake` in the
  PATH and access to GitHub. About 1,050 modules, almost all of Mathlib, are compiled the first time (970 of them took 7
  minutes with 4 threads); after that it takes one to three minutes.
* `logs/`: output of the last run.
* `body.md`: short version. `NOTES.md`: working notes.

Use of AI. Claude Opus 5.6 in Claude Code wrote the proofs, the Lean code and the text at the request of Daniel Seijo.
No human mathematician has checked them.
