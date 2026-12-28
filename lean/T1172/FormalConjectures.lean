import T1172.Statement
import T1172.BHT.Final
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
The statements of the file for Problem 1172 in google-deepmind/formal-conjectures (28 December 2026)
follow from the theorems of this folder.

The definitions `OrdinalRamsey` and `GCH` below are copied from that project:
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
`GCH` is copied verbatim; for `OrdinalRamsey` only the documentation comments were removed.

The definition of the relation there uses graphs; `iff_arrow` proves that it is equivalent to `Arrow`.
That file has no statement for parts (4) and (5).
-/

open Cardinal Ordinal
universe u
namespace T1172.FC
def OrdinalRamsey (α β γ : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ s, blue.IsClique s ∧ typeLT s = γ)
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)
theorem iff_arrow (α β γ : Ordinal.{u}) : OrdinalRamsey α β γ ↔ T1172.Arrow α β γ := by
  constructor
  · intro h r
    let red : SimpleGraph α.ToType :=
      { Adj := fun a b => (a < b ∧ r a b) ∨ (b < a ∧ r b a)
        symm := ⟨fun a b h => h.symm⟩
        loopless := ⟨fun a h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩ }
    rcases h red redᶜ isCompl_compl with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · refine Or.inl ⟨s, h2, fun a ha b hb hab => ?_⟩
      rcases h1 ha hb hab.ne with h | h
      · exact h.2
      · exact absurd h.1 hab.not_gt
    · refine Or.inr ⟨s, h2, fun a ha b hb hab hr => ?_⟩
      have h3 := h1 ha hb hab.ne
      rw [SimpleGraph.compl_adj] at h3
      exact h3.2 (Or.inl ⟨hab, hr⟩)
  · intro h red blue hc
    have hb : blue = redᶜ := hc.compl_eq.symm
    subst hb
    rcases h red.Adj with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · refine Or.inl ⟨s, fun a ha b hb hab => ?_, h1⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2 a ha b hb h
      · exact (h2 b hb a ha h).symm
    · refine Or.inr ⟨s, fun a ha b hb hab => ?_, h1⟩
      rw [SimpleGraph.compl_adj]
      refine ⟨hab, ?_⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2 a ha b hb h
      · exact fun h3 => h2 b hb a ha h h3.symm
theorem gch (h : GCH) : T1172.GCH.{0} := by
  intro c hc
  obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.2 hc
  rw [h o, Cardinal.succ_aleph, Order.succ_eq_add_one]
theorem z (h : GCH) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1 := by
  have := congrArg Cardinal.lift.{u} (gch h).zero
  simpa using this
theorem o (h : GCH) : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2 := by
  have := congrArg Cardinal.lift.{u} (gch h).one
  simpa using this
/-- The types of parts 1, 2, 3 are those of the Formal Conjectures file, for every universe. -/
theorem part1 : GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) := fun h =>
  (iff_arrow _ _ _).2 (T1172.part1 (o h))
theorem part2 : GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := fun h =>
  (iff_arrow _ _ _).2 (T1172.part2 (z h) (o h))
/-- Part 3 from the 1993 relation, using only `2 ^ ℵ₀ = ℵ₁`. -/
theorem part3_of_BHT (BHT : OrdinalRamsey.{u} (ω_ 2) (ω_ 1 ^ (ω + 2) + 1) (ω_ 1 + 2)) :
    GCH → OrdinalRamsey.{u} (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := fun h =>
  (iff_arrow _ _ _).2 (T1172.part3 (z h) ((iff_arrow _ _ _).1 BHT))
/-- Part 3 without a further hypothesis. -/
theorem part3 : GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := fun h =>
  (iff_arrow _ _ _).2 (T1172.part3_gch (z h) (o h))
/-- The negative answer to part 5 (DotCSV), in the same terms. -/
theorem part5 : GCH → ¬ ∀ ξ : Ordinal.{0}, ξ < ω_ 2 → OrdinalRamsey (ω_ 2) ξ ξ := fun h hall =>
  T1172.part5 (gch h).zero ((iff_arrow _ _ _).1 (hall _ T1172.part5_lt))
-- sanity of the ordinals used
example : ω_ (1 : Ordinal.{0}) = (Order.succ ℵ₀).ord := by rw [Cardinal.succ_aleph0, Cardinal.ord_aleph]
example : ω_ (2 : Ordinal.{0}) = (Order.succ (Order.succ ℵ₀)).ord := by
  rw [Cardinal.succ_aleph0, T1172.succ_aleph_one, Cardinal.ord_aleph]
example : ω_ (1 : Ordinal.{0}) ^ (ω + 2) = ω_ 1 ^ ω * ω_ 1 * ω_ 1 := by
  rw [show (ω + 2 : Ordinal.{0}) = ω + 1 + 1 by rw [add_assoc, one_add_one_eq_two],
    Ordinal.opow_add_one, Ordinal.opow_add_one]
#print axioms iff_arrow
#print axioms part1
#print axioms part2
#print axioms part3
#print axioms part3_of_BHT
#print axioms part5
end T1172.FC
