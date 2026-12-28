# 1172 - discarded (27 Dec 2026): parts 2 and 3 claimed proved in Lean under GCH (tokengr1nder/Erdos1172, 20 Nov 2026; index plasma-ai/erdos). Part 1 as worded is a corollary of Erdos-Rado. What is left is omega_3 -> (omega_2+2)^2_omega under GCH (original wording in BHT93); WALL, no idea. (Added later: this line forgot part 5 of the printed problem, which was still without a recorded answer here; DotCSV's theorem of 18 Dec 2026 answers it.)

## Second attempt, 28 Dec 2026 (night): WALL

Target: the original first item of BHT 1993 (p. 2 of arXiv math/9311207), omega_3 -> (omega_2+2)^2_omega under GCH, in either direction. No theorem was obtained. Everything below is a sketch, not a proof.

Prior work found: tokengr1nder/Erdos1172 (its README says that this item remains open), Theodore-Liu/erdos-1172-lean, plasma-ai/erdos page E1172 (missed at the time: lefttosolve2/open-math-agents, a full Lean proof of parts 1-3, and the lean4human repositories, statements only); Shelah Sh:761 (arXiv math/0103155): kappa strongly compact, lambda > kappa regular, zeta, theta < kappa imply (2^{<lambda})^+ -> (lambda+zeta)^2_theta.

Negative direction (a GCH model with omega_3 -/-> (omega_2+2)^2_omega):
- Colouring pairs along a simplified (omega_2,1)-morass by the word of comparisons. Finite fragments (programs in a temporary folder) show short chains only, but the argument has a gap: positions ABOVE the two top points are not determined, so omega_2 many different ones can occur. 
- Such morasses at lambda = kappa^+ seem to be addable by <lambda-directed closed forcing, so they should be compatible with kappa supercompact, where Sh:761 gives the positive relation. A proof that uses only the morass therefore cannot be right in general.
- Forcing with conditions of size omega_1 whose new rows are "good" (no fibre of colour i contains an edge of colour i): closure is trivial, the omega_3-chain condition needs a good row on every condition, and good rows are lost at limits of cofinality omega_1. A numerical version (rows that majorise the colouring on all of the smaller set) is impossible under CH, by omega_2 -> (omega+1)^2_omega.

Positive direction (consistency of the relation with GCH from a large cardinal collapsed to omega_2, or from a normal omega_2-dense ideal on omega_2):
- The limit function G of Sh:761 can be obtained from a generic ultrafilter on omega_2. The step that fails is Lemma 1.5 there: a set of size < kappa that is bad for every partition into omega parts. After the collapse such a set would have size omega_1 = 2^omega, and sets of that size can be good while the whole is not.

## Third attempt, 28 Dec 2026 (night, lane complete3): partial result

Scope: the printed five parts, not the 1993 wording of part 1 (the WALL above stands for that one).

- Part 5 is refuted by DotCSV's theorem for 1170 (18 Dec 2026), and the manuscript itself says so (abstract; section 1). Read line by line, no gap; own proof written for all tau with 2^tau = tau^+, tau colours, no parity sums.
- Parts 2 and 3 (first proved by tokengr1nder): one extension theorem (PROOF.md, Theorem 2). Part 3 uses BHT 1993, Theorem 4.1, for kappa = omega_1, k = 1; the appendix proves what is needed under 2^kappa = kappa^+.
- Part 1: Erdos-Rado. Part 4: Laver 1982, Foreman-Hajnal 2003, quoted from secondary sources only.
- Lean: all of it except part 4 and the general BHT 4.1. Lean kernel, leanchecker and nanoda agree. The check script was tested with a `sorry` and with a stronger statement in place of part 2; it fails on both.
- NOT done: a rebuild of tokengr1nder/Erdos1172 on a rented machine. The permission system of the session refused the command, and it was not tried in another way.
- The Mathlib binary cache (cache.mathlib.org) was not used: its robots.txt excludes Claude agents. Mathlib was compiled from the GitHub source.

Searches (28 Dec 2026): ghprior.sh, status.py (open; one accepted partial claim, Erdos-Rado for part 1, and one pending, tokengr1nder), mm.py (0 partials), ztitle.py, dcs.py, prior.py (OpenAlex answered 429), ghtree.py, branches of dotcsv/ErdosProblems (918, 919, 1170, main; the number 1172 does not occur, but the 1170 manuscript answers part 5), plasma-ai claims (Erdos-Rado, tokengr1nder), GitHub by name of the relation, four web searches. No earlier statement of Theorem 2 or Corollary B found, except tokengr1nder's special case of Theorem 2 (kappa = omega_1, mu = nu = 2, rho indecomposable; Erdos1172/Part3TwoSuccessorBootstrap.lean, line 137). Missed in this search and found by the second referee: lefttosolve2/open-math-agents, proofs/erdos-1172.lean, commit abfbdd8e (21 Dec 2026), a Lean proof of parts 1-3 without the BHT hypothesis; the site's own report of 28 July 2026; lean4human (statements only).
Not opened: Komjath, The Erdos-Hajnal problem list, Bull. Symb. Logic 2025 (only its bibliography is visible); Hajnal-Larson, Partition relations (host answers 403); Laver 1982; Foreman-Hajnal 2003.

Weak points: (a) Theorem 2 is short, so it may be known to specialists, and a special case is already in tokengr1nder's repository; (b) in PROOF.md, section 4, part 3 rests on BHT 4.1, a published theorem; the appendix replaces it under GCH, but no referee has read the appendix (only Lean has checked it); (c) part 4 is only quoted and needs a huge cardinal; (d) all five answers are due to others, so this is submitted as a partial result; (e) Theorem 3 contradicts a published theorem of Garti (Order 36, 2019, Theorem 2.1); the gap in that proof was found by DotCSV and we agree with it.

Failed idea for omega_3 -> (omega_2+2)^2_omega: the same division argument needs a set Z above alpha_0 with aleph_0^|Z| < kappa = omega_2 such that every f: Z -> omega has z, z' with f(z) = f(z') = c(z,z'). Z must be countable, and then an injective f has no such pair.

## Review before publication

Two AI referees (Claude agents) read the text on 28 December 2026.

First referee (proofs and Lean): correct. All proofs were derived again by hand, the Lean files were rebuilt from source, eight changed statements failed to compile as they should. Changes made:
- Theorem 3 (iii): the case s = t and the induction on max(s,t) are now stated. In 5.4, "R" is now "R_t for the first column t".
- The conflict with Garti's Theorem 2.1 is now stated and credited to DotCSV (section 7 of that manuscript).
- Hypotheses made explicit in body.md (theta a cardinal; tau infinite; regular kappa; finite n); the reason in "Method" completed.
- Section 7 says that fact F1 is proved by hand only.
- `lean/T1172/FormalConjectures.lean` is based on a file written by this referee (`iff_arrow`, `gch`, parts 1, 2, 3 from BHT, 5). We added the licence note and part 3 without the hypothesis.

Second referee (priority and scope): the text was not to be submitted as it stood, because every printed part had been answered before. Changes made:
- Title and opening: none of the five answers was first obtained here; submitted as a partial result.
- The sentence that claimed as ours the remark that DotCSV's theorem settles part 5 was false and is gone.
- Added: the second Lean proof of parts 1-3 (lefttosolve2/open-math-agents), the site's report of 28 July 2026, tokengr1nder's special case of Theorem 2.
- Part 4: GCH is now attributed correctly (Eskew-Hayut with Foreman-Hajnal, through the site's report). The referee proposed another argument (forcing GCH above aleph_2 without adding colourings); we did not use it.
- The 1993 question is described as "no answer known to us".

Added after the reviews and read by no referee: the appendix of PROOF.md and `lean/T1172/BHT/` (four files, about 1,520 lines). It compiles without `sorry`, with the three standard axioms, and leanchecker and nanoda accept it. Two earlier Lean proofs of part 3 without the BHT hypothesis exist.
