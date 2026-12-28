import T1172.Parts
import T1172.Neg

/-!
Files in this folder: the two-colour case of Theorem 4.1 of Baumgartner, Hajnal and Todorčević (1993),
under `κ ^ {<κ} = κ` and `2 ^ κ = κ⁺`. See the appendix of PROOF.md. Not needed by the other files.

A normal ideal on a well-order of type `κ⁺`, defined without closed unbounded sets, and
elementary tools for well-orders of type `κ` (`κ` regular).

`NS κ S` says that there is a function `g` on `S` which attaches to every `a ∈ S` a finite list of
subsets of `Iio a`, each of size less than `κ`, such that every fibre of `g` is bounded.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

section Thin
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] {κ : Cardinal.{u}}

/-- The normal ideal. -/
def NS (κ : Cardinal.{u}) (S : Set W) : Prop :=
  ∃ g : W → List (Set W), (∀ a ∈ S, ∀ L ∈ g a, L ⊆ Iio a ∧ #L < κ) ∧
    ∀ l, ∃ b, ∀ a ∈ S, g a = l → a < b

omit [WellFoundedLT W] in
lemma NS.mono {S S' : Set W} (h : NS κ S') (hS : S ⊆ S') : NS κ S := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun a ha => h1 a (hS ha), fun l => (h2 l).imp fun b hb a ha => hb a (hS ha)⟩

omit [WellFoundedLT W] in
lemma thin_of_bounded {S : Set W} (b : W) (h : ∀ a ∈ S, a < b) : NS κ S :=
  ⟨fun _ => [], fun a _ L hL => by simp at hL, fun _ => ⟨b, fun a ha _ => h a ha⟩⟩

/-- Pressing down. -/
lemma thin_of_fibers (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W}
    (g : W → List (Set W)) (hg : ∀ a ∈ S, ∀ L ∈ g a, L ⊆ Iio a ∧ #L < κ)
    (h : ∀ l, NS κ {a ∈ S | g a = l}) : NS κ S := by
  choose G hG1 hG2 using h
  refine ⟨fun a => g a ++ G (g a) a, ?_, ?_⟩
  · intro a ha L hL
    rcases List.mem_append.1 hL with h | h
    · exact hg a ha L h
    · exact hG1 (g a) a ⟨ha, rfl⟩ L h
  · intro l
    choose b hb using fun n : ℕ => hG2 (l.take n) (l.drop n)
    obtain ⟨c, hc⟩ := bounded hκ.aleph0_le hW (Set.range b)
      ((Set.countable_range b).le_aleph0.trans hκ.aleph0_le)
    refine ⟨c, fun a ha hal => ?_⟩
    have h1 : g a = l.take (g a).length := by rw [← hal]; simp
    have h2 : G (g a) a = l.drop (g a).length := by rw [← hal]; simp
    refine (hb (g a).length a ⟨ha, h1⟩ ?_).trans (hc _ ⟨_, rfl⟩)
    rw [← h1]; exact h2

lemma press (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W} (hS : ¬ NS κ S)
    (g : W → List (Set W)) (hg : ∀ a ∈ S, ∀ L ∈ g a, L ⊆ Iio a ∧ #L < κ) :
    ∃ l, ¬ NS κ {a ∈ S | g a = l} := by
  by_contra h
  push Not at h
  exact hS (thin_of_fibers hκ hW g hg h)

lemma thin_union (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {A B : Set W}
    (hA : NS κ A) (hB : NS κ B) : NS κ (A ∪ B) := by
  classical
  refine thin_of_fibers hκ hW (fun a => if a ∈ A then [∅] else []) ?_ ?_
  · intro a _ L hL
    split_ifs at hL
    · rw [List.mem_singleton] at hL
      subst hL
      exact ⟨empty_subset _, by simpa using hκ.pos⟩
    · simp at hL
  · intro l
    by_cases hl : l = [∅]
    · refine hA.mono ?_
      rintro a ⟨_, ha⟩
      by_contra h
      rw [ite_eq_right h, hl] at ha
      simp at ha
    · refine hB.mono ?_
      rintro a ⟨h1 | h1, ha⟩
      · rw [ite_eq_left h1] at ha
        exact absurd ha.symm hl
      · exact h1

lemma thin_diag (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {Z : W → Set W}
    (h : ∀ x, NS κ (Z x)) : NS κ {a | ∃ x < a, a ∈ Z x} := by
  classical
  refine thin_of_fibers hκ hW (fun a => if h : ∃ x < a, a ∈ Z x then [{h.choose}] else []) ?_ ?_
  · intro a ha L hL
    rw [dite_eq_left (show ∃ x < a, a ∈ Z x from ha), List.mem_singleton] at hL
    subst hL
    refine ⟨by simpa using ha.choose_spec.1, ?_⟩
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le hκ.aleph0_le
  · intro l
    by_cases hne : ∃ a, a ∈ {a | ∃ x < a, a ∈ Z x} ∧
      (if h : ∃ x < a, a ∈ Z x then [({h.choose} : Set W)] else []) = l
    · obtain ⟨a₀, ha₀, hl⟩ := hne
      rw [dite_eq_left (show ∃ x < a₀, a₀ ∈ Z x from ha₀)] at hl
      refine (h ha₀.choose).mono ?_
      rintro a ⟨ha, hal⟩
      rw [dite_eq_left (show ∃ x < a, a ∈ Z x from ha), ← hl] at hal
      have h1 : ha.choose = ha₀.choose := by simpa using hal
      have h2 := ha.choose_spec.2
      rwa [h1] at h2
    · refine (h (Classical.choice ?_)).mono ?_
      · by_contra h1
        rw [not_nonempty_iff] at h1
        have h2 := type_eq_zero_of_empty (α := W) (· < ·)
        rw [hW, ord_eq_zero] at h2
        exact (succ_ne_zero κ) h2
      · rintro a ⟨ha, hal⟩
        exact absurd ⟨a, ha, hal⟩ hne

lemma thin_iUnion (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {ι : Type u} (hι : #ι ≤ κ)
    {Z : ι → Set W} (h : ∀ i, NS κ (Z i)) : NS κ (⋃ i, Z i) := by
  classical
  have h1 : #ι ≤ #W := by rw [mk_of_type hW]; exact hι.trans (le_succ κ)
  obtain ⟨j⟩ := h1
  obtain ⟨b, hb⟩ := bounded hκ.aleph0_le hW (Set.range j) (mk_range_le.trans hι)
  have h2 : NS κ {a | ∃ x < a, a ∈ {a : W | ∃ i, j i = x ∧ a ∈ Z i}} := by
    refine thin_diag hκ hW fun x => ?_
    by_cases hx : ∃ i, j i = x
    · obtain ⟨i, rfl⟩ := hx
      refine (h i).mono ?_
      rintro a ⟨i', hi', ha⟩
      rwa [j.injective hi'] at ha
    · refine thin_of_bounded b ?_
      rintro a ⟨i, hi, -⟩
      exact absurd ⟨i, hi⟩ hx
  obtain ⟨b', hb'⟩ := bounded hκ.aleph0_le hW {b}
    (by rw [mk_singleton]; exact one_le_aleph0.trans hκ.aleph0_le)
  refine (thin_union hκ hW h2 (thin_of_bounded (S := Iic b) b' ?_)).mono ?_
  · intro a ha
    exact lt_of_le_of_lt ha (hb' b rfl)
  · intro a ha
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    rcases le_or_gt a b with h3 | h3
    · exact Or.inr h3
    · exact Or.inl ⟨j i, (hb _ ⟨i, rfl⟩).trans h3, i, rfl, hi⟩

lemma thin_iUnion_nat (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord)
    {Z : ℕ → Set W} (h : ∀ i, NS κ (Z i)) : NS κ (⋃ i, Z i) := by
  have h1 := thin_iUnion hκ hW (ι := ULift.{u} ℕ) (by simpa using hκ.aleph0_le)
    (Z := fun i => Z i.down) (fun i => h i.down)
  refine h1.mono ?_
  intro a ha
  obtain ⟨i, hi⟩ := mem_iUnion.1 ha
  exact mem_iUnion.2 ⟨⟨i⟩, hi⟩

/-- A union of members of a list. -/
def LU (l : List (Set W)) : Set W := {x | ∃ M ∈ l, x ∈ M}

omit [LinearOrder W] [WellFoundedLT W] in
lemma card_LU (hκ : κ.IsRegular) (l : List (Set W)) (h : ∀ M ∈ l, #M < κ) : #(LU l) < κ := by
  induction l with
  | nil =>
    have : LU ([] : List (Set W)) = ∅ := by ext x; simp [LU]
    rw [this]; simpa using hκ.pos
  | cons M l ih =>
    have h1 : LU (M :: l) = M ∪ LU l := by ext x; simp [LU]
    rw [h1]
    refine (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le (h M (by simp)) ?_)
    exact ih fun N hN => h N (by simp [hN])

/-- The whole space is not thin. -/
lemma not_thin_univ (hκ : κ.IsRegular) (hpow : ∀ σ < κ, κ ^ σ ≤ κ)
    (hW : typeLT W = (succ κ).ord) : ¬ NS κ (Set.univ : Set W) := by
  rintro ⟨g, hg1, hg2⟩
  obtain ⟨L, hL1, hL2⟩ := reflect hκ le_rfl hpow hW (fun a L => L = LU (g a)) (fun a =>
    ⟨LU (g a), fun x ⟨M, hM, hx⟩ => (hg1 a (mem_univ a) M hM).1 hx,
      card_LU hκ _ fun M hM => (hg1 a (mem_univ a) M hM).2, rfl⟩)
  have h1 : {a | L ⊆ Iio a ∧ L = LU (g a)} ⊆
      ⋃ l : List (Set L), {a | g a = l.map (fun M => Subtype.val '' M)} := by
    rintro a ⟨-, ha⟩
    refine mem_iUnion.2 ⟨(g a).map (fun M => Subtype.val ⁻¹' M), ?_⟩
    rw [mem_ofPred_eq, List.map_map]
    conv_lhs => rw [← List.map_id (g a)]
    refine List.map_congr_left fun M hM => ?_
    rw [Function.comp_apply, Subtype.image_preimage_coe, id]
    refine (inter_eq_right.2 ?_).symm
    intro x hx
    rw [ha]
    exact ⟨M, hM, hx⟩
  have h2 : #(List (Set L)) ≤ κ := by
    refine (mk_list_le_max _).trans (max_le hκ.aleph0_le ?_)
    rw [mk_set]
    exact (power_le_power_right ((show (2 : Cardinal.{u}) ≤ ℵ₀ by
      exact_mod_cast (natCast_lt_aleph0 (n := 2)).le).trans hκ.aleph0_le)).trans (hpow _ hL1)
  have h3 : #(⋃ l : List (Set L), {a | g a = l.map (fun M => Subtype.val '' M)}) ≤ κ := by
    refine (mk_iUnion_le _).trans ?_
    refine (mul_le_mul' h2 (ciSup_le' fun l => ?_)).trans (mul_eq_self hκ.aleph0_le).le
    obtain ⟨b, hb⟩ := hg2 (l.map (fun M => Subtype.val '' M))
    exact (mk_le_mk_of_subset fun a ha => hb a (mem_univ a) ha).trans (mk_Iio_le hW b)
  have h4 := (mk_le_mk_of_subset h1).trans h3
  rw [hL2, mk_of_type hW] at h4
  exact absurd h4 (lt_succ κ).not_ge

lemma nonthin_above (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W}
    (hS : ¬ NS κ S) (b : W) : ¬ NS κ {a ∈ S | b < a} := by
  intro h
  obtain ⟨b', hb'⟩ := bounded hκ.aleph0_le hW {b}
    (by rw [mk_singleton]; exact one_le_aleph0.trans hκ.aleph0_le)
  refine hS ((thin_union hκ hW h (thin_of_bounded (S := Iic b) b'
    fun a ha => lt_of_le_of_lt ha (hb' b rfl))).mono fun a ha => ?_)
  rcases le_or_gt a b with h3 | h3
  · exact Or.inr h3
  · exact Or.inl ⟨ha, h3⟩

lemma nonthin_nonempty (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W}
    (hS : ¬ NS κ S) : ∃ a, a ∈ S := by
  by_contra h
  push Not at h
  obtain ⟨b, -⟩ := bounded hκ.aleph0_le hW (∅ : Set W) (by simp)
  exact hS (thin_of_bounded b fun a ha => absurd ha (h a))

lemma nonthin_card (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W}
    (hS : ¬ NS κ S) : #S = #W := by
  refine card_eq_of_not_le hW fun h => hS ?_
  obtain ⟨b, hb⟩ := bounded hκ.aleph0_le hW S h
  exact thin_of_bounded b hb

lemma nonthin_split (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S A : Set W}
    (hS : ¬ NS κ S) (hA : NS κ {a ∈ S | a ∈ A}) : ¬ NS κ {a ∈ S | a ∉ A} := by
  intro h
  refine hS ((thin_union hκ hW hA h).mono fun a ha => ?_)
  by_cases h1 : a ∈ A
  · exact Or.inl ⟨ha, h1⟩
  · exact Or.inr ⟨ha, h1⟩

end Thin

section Kappa
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {κ : Cardinal.{u}}

lemma boundedK (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) (S : Set K) (hS : #S < κ) :
    ∃ b, ∀ s ∈ S, s < b := by
  by_contra hcon
  push Not at hcon
  have h1 : (Set.univ : Set K) ⊆ ⋃ s : S, Iic (s : K) := by
    intro x _
    obtain ⟨s, hs, hx⟩ := hcon x
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  have h2 : #(⋃ s : S, Iic (s : K)) < κ := by
    refine (card_iUnion_lt_iff_forall_of_isRegular hκ hS).2 fun s => ?_
    rw [← Iio_insert]
    refine mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le (mk_Iio_lt' hK _) ?_)
    exact one_lt_aleph0.trans_le hκ.aleph0_le
  have h3 := (mk_le_mk_of_subset h1).trans_lt h2
  rw [mk_univ, mk_of_type' hK] at h3
  exact h3.false

lemma boundedF (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) {ι : Type u} (hι : #ι < κ)
    (f : ι → K) : ∃ b, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := boundedK hκ hK (Set.range f) (mk_range_le.trans_lt hι)
  exact ⟨b, fun i => hb _ ⟨i, rfl⟩⟩

lemma exists_gtK (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) (a : K) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := boundedK hκ hK {a} (by
    rw [mk_singleton]; exact one_lt_aleph0.trans_le hκ.aleph0_le)
  exact ⟨b, hb a rfl⟩

lemma nonemptyK (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) : Nonempty K := by
  obtain ⟨b, -⟩ := boundedK hκ hK ∅ (by simpa using hκ.pos)
  exact ⟨b⟩

/-- Recursive construction along `K`. -/
lemma exists_rec {X : Type u} [Nonempty X] (P : K → (K → X) → X → Prop)
    (hP : ∀ k f g x, (∀ j < k, f j = g j) → P k f x → P k g x)
    (h : ∀ k f, (∀ j < k, P j f (f j)) → ∃ x, P k f x) : ∃ s : K → X, ∀ k, P k s (s k) := by
  classical
  let x₀ : X := Classical.arbitrary X
  let ext : (k : K) → ((j : K) → j < k → X) → K → X :=
    fun k ih j => if hj : j < k then ih j hj else x₀
  let F : (k : K) → ((j : K) → j < k → X) → X := fun k ih =>
    if hx : ∃ x, P k (ext k ih) x then hx.choose else x₀
  let s : K → X := (wellFounded_lt (α := K)).fix F
  have hs : ∀ k, s k = F k (fun j _ => s j) := fun k => (wellFounded_lt (α := K)).fix_eq F k
  refine ⟨s, fun k => ?_⟩
  induction k using (wellFounded_lt (α := K)).induction with
  | _ k ih =>
    have h1 : ∀ j < k, s j = ext k (fun j _ => s j) j := fun j hj => by
      simp only [ext, hj, dite_true]
    have h2 : ∃ x, P k (ext k (fun j _ => s j)) x := by
      obtain ⟨x, hx⟩ := h k s ih
      exact ⟨x, hP k _ _ x h1 hx⟩
    have h3 : s k = h2.choose := by rw [hs k]; exact dite_eq_left h2
    rw [h3]
    exact hP k _ _ _ (fun j hj => (h1 j hj).symm) h2.choose_spec

lemma exists_strictMono_seq (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) (P : K → K → Prop)
    (h : ∀ i b, ∃ j, b ≤ j ∧ P i j) : ∃ φ : K → K, StrictMono φ ∧ ∀ i, P i (φ i) := by
  have := nonemptyK hκ hK
  obtain ⟨φ, hφ⟩ := exists_rec (K := K) (X := K) (fun k f x => (∀ j < k, f j < x) ∧ P k x)
    (by
      rintro k f g x hfg ⟨h1, h2⟩
      exact ⟨fun j hj => by rw [← hfg j hj]; exact h1 j hj, h2⟩)
    (by
      intro k f _
      obtain ⟨b, hb⟩ := boundedF hκ hK (mk_Iio_lt' hK k) (fun j : Iio k => f j)
      obtain ⟨j, hj1, hj2⟩ := h k b
      exact ⟨j, fun i hi => (hb ⟨i, hi⟩).trans_le hj1, hj2⟩)
  exact ⟨φ, fun i j hij => (hφ j).1 i hij, fun i => (hφ i).2⟩

lemma le_of_strictMonoK {φ : K → K} (hφ : StrictMono φ) (i : K) : i ≤ φ i := by
  by_contra h
  push Not at h
  induction i using (wellFounded_lt (α := K)).induction with
  | _ i ih => exact ih (φ i) h (hφ h)

/-- Every set of size at most `κ` is a surjective image of `K`. -/
lemma exists_surj (hK : typeLT K = κ.ord) {β : Type u} [Nonempty β] (hβ : #β ≤ κ) :
    ∃ f : K → β, Function.Surjective f := by
  rw [← mk_of_type' hK] at hβ
  obtain ⟨g⟩ := hβ
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

/-- Bookkeeping: every value is taken cofinally often. -/
lemma exists_book (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) {β : Type u} [Nonempty β]
    (hβ : #β ≤ κ) : ∃ f : K → β, ∀ y b, ∃ k, b < k ∧ f k = y := by
  have := nonemptyK hκ hK
  have h1 : #(β × K) ≤ κ := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_of_type' hK]
    exact (mul_le_mul_left hβ κ).trans (mul_eq_self hκ.aleph0_le).le
  obtain ⟨f, hf⟩ := exists_surj hK h1
  refine ⟨fun k => (f k).1, fun y b => ?_⟩
  by_contra hcon
  push Not at hcon
  choose g hg using fun k : K => hf (y, k)
  have h2 : Function.Injective g := by
    intro k k' hkk
    have h3 := hg k
    rw [hkk, hg k'] at h3
    exact (Prod.ext_iff.1 h3).2.symm
  have h3 : ∀ k, g k ∈ Iic b := fun k => by
    by_contra h4
    exact hcon (g k) (not_le.1 h4) (by rw [hg k])
  have h4 : #K ≤ #(Iic b) :=
    mk_le_of_injective (f := fun k => (⟨g k, h3 k⟩ : Iic b))
      fun k k' h => h2 (Subtype.ext_iff.1 h)
  rw [mk_of_type' hK, ← Iio_insert] at h4
  refine absurd h4 (not_le.2 (mk_insert_le.trans_lt ?_))
  exact Cardinal.add_lt_of_lt hκ.aleph0_le (mk_Iio_lt' hK _) (one_lt_aleph0.trans_le hκ.aleph0_le)

end Kappa

end T1172
