import T1172.Neg

/-!
# Problem 1172, collected statements

`Arrow α β γ` (file `Basic.lean`) is the ordinary partition relation `α → (β, γ)²`.
The only hypothesis besides instances of GCH is `BHT`, the case `κ = ω₁`, `k = 1`, `n = 2` of
Theorem 4.1 of Baumgartner, Hajnal and Todorčević (1993); it is used for part (3) only.
`part3_gch` in `BHT/Final.lean` proves part (3) without it.
Part (4) of the problem, a consistency statement, is not treated here.

None of the answers is first obtained here. Part (1) is due to Erdős and Rado (1956); parts (2) and (3)
were first proved in Lean by tokengr1nder (November 2026); the refutation in part (5) is DotCSV's
theorem of December 2026. See PROOF.md, section 0.
-/

open Ordinal Cardinal Order

universe u

namespace T1172

/-- The generalised continuum hypothesis. -/
def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal.{u}) ^ c = succ c

lemma GCH.zero (h : GCH.{u}) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1 := by
  rw [h ℵ₀ le_rfl]; exact succ_aleph0

lemma GCH.one (h : GCH.{u}) : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2 := by
  rw [h _ (aleph0_le_aleph 1), succ_aleph_one]

/-- Parts (1), (2), (3) of the problem, and the refutation of the stronger form in part (5). -/
theorem erdos_1172 (h : GCH.{u})
    (BHT : Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 ^ (ω + 2) + 1) (ω_ 1 + 2)) :
    Arrow (ω_ (3 : Ordinal.{u})) (ω_ 2) (ω_ 1 + 2) ∧
    Arrow (ω_ (3 : Ordinal.{u})) (ω_ 2 + ω_ 1) (ω_ 2 + ω) ∧
    Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) ∧
    ¬ ∀ ξ < ω_ (2 : Ordinal.{u}), Arrow (ω_ 2) ξ ξ :=
  ⟨part1 h.one, part2 h.zero h.one, part3 h.zero BHT,
    fun hall => part5 h.zero (hall _ part5_lt)⟩

/-- Under GCH, `ω₃ → (ω₂ + μ, ω₂ + ν)²` for all `μ < ω₂` and all `ν < ω₁`. -/
theorem part2_strong (h : GCH.{u}) {μ ν : Ordinal.{u}} (hμ : μ < ω_ 2) (hν : ν < ω_ 1) :
    Arrow (ω_ (3 : Ordinal.{u})) (ω_ 2 + μ) (ω_ 2 + ν) := by
  have h1 : μ.card ≤ ℵ_ 1 := by
    rw [← ord_aleph, lt_ord, ← succ_aleph_one] at hμ
    exact lt_succ_iff.1 hμ
  have h2 : ν.card < ℵ_ 1 := by
    rw [← ord_aleph, lt_ord] at hν; exact hν
  have h3 := theoremB regular_aleph_two le_rfl (pow_le_aleph_two h.one) (μ := μ) (ν := ν)
    (h1.trans_lt aleph_one_lt_two) (h2.trans aleph_one_lt_two)
    (((Cardinal.power_le_power_right h1).trans (pow_le_aleph_one h.zero _ h2)).trans_lt
      aleph_one_lt_two)
  rwa [succ_aleph_two, ord_aleph, ord_aleph] at h3

#print axioms erdos_1172
#print axioms part2_strong
#print axioms theoremA
#print axioms theoremB

end T1172
