import T1172.Basic

/-!
Finite words attached to pairs `a < t`, following the method of DotCSV's solution of
Problem 1170, for an arbitrary infinite cardinal `τ` in place of `ℵ₀`.
`K` is a well-order of type `τ⁺`, `W` a well-order in which every initial segment has size
at most `τ⁺`.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

lemma card_iUnion_le {α ι : Type u} {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hι : #ι ≤ τ)
    {X : ι → Set α} (h : ∀ i, #(X i) ≤ τ) : #(⋃ i, X i) ≤ τ :=
  (mk_iUnion_le _).trans ((mul_le_mul' hι (ciSup_le' h)).trans (mul_eq_self hτ).le)

section
variable {W K : Type u} [LinearOrder W] [WellFoundedLT W] [LinearOrder K] [WellFoundedLT K]
  {τ : Cardinal.{u}}

/-- Every point has at most `τ` predecessors in the set. -/
def Thin (τ : Cardinal.{u}) (X : Set W) : Prop := ∀ x ∈ X, #{y | y ∈ X ∧ y < x} ≤ τ

/-- Covered by at most `τ` thin sets. -/
def Sm (τ : Cardinal.{u}) (X : Set W) : Prop :=
  ∃ ι : Type u, #ι ≤ τ ∧ ∃ C : ι → Set W, (∀ i, Thin τ (C i)) ∧ X ⊆ ⋃ i, C i

omit [WellFoundedLT W] in
lemma Sm.mono {X Y : Set W} (h : Sm τ Y) (hXY : X ⊆ Y) : Sm τ X := by
  obtain ⟨ι, h1, C, h2, h3⟩ := h
  exact ⟨ι, h1, C, h2, hXY.trans h3⟩

omit [WellFoundedLT W] in
lemma Thin.sm (hτ : ℵ₀ ≤ τ) {X : Set W} (h : Thin τ X) : Sm τ X :=
  ⟨PUnit, by simpa using one_le_aleph0.trans hτ, fun _ => X, fun _ => h,
    fun _ hx => mem_iUnion.2 ⟨⟨⟩, hx⟩⟩

omit [WellFoundedLT W] in
lemma sm_of_card (hτ : ℵ₀ ≤ τ) {X : Set W} (h : #X ≤ τ) : Sm τ X :=
  Thin.sm hτ fun _ _ => (mk_le_mk_of_subset fun _ hy => hy.1).trans h

omit [WellFoundedLT W] in
lemma Sm.iUnion (hτ : ℵ₀ ≤ τ) {ι : Type u} (hι : #ι ≤ τ) {X : ι → Set W}
    (h : ∀ i, Sm τ (X i)) : Sm τ (⋃ i, X i) := by
  choose J h1 C h2 h3 using h
  refine ⟨Σ i, J i, ?_, fun p => C p.1 p.2, fun p => h2 p.1 p.2, ?_⟩
  · rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hι (ciSup_le' h1)).trans (mul_eq_self hτ).le)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 i hi)
    exact mem_iUnion.2 ⟨⟨i, j⟩, hj⟩

omit [WellFoundedLT W] in
lemma Sm.union (hτ : ℵ₀ ≤ τ) {X Y : Set W} (hX : Sm τ X) (hY : Sm τ Y) : Sm τ (X ∪ Y) := by
  have h : Sm τ (⋃ i : ULift.{u} Bool, (if i.down then X else Y)) := by
    refine Sm.iUnion hτ ?_ fun i => ?_
    · exact (lt_aleph0_of_finite _).le.trans hτ
    · split_ifs
      · exact hX
      · exact hY
  refine h.mono ?_
  rintro x (hx | hx)
  · exact mem_iUnion.2 ⟨⟨true⟩, by simpa using hx⟩
  · exact mem_iUnion.2 ⟨⟨false⟩, by simpa using hx⟩

/-- The system of words. `u t` numbers the predecessors of `t`, `d t a` is the point of `[a, t)`
with the least number and `x t a` is the word of the pair. -/
structure Walk (u : W → W → K) (d : W → W → W) (x : W → W → List K) : Prop where
  inj : ∀ t a b, a < t → b < t → u t a = u t b → a = b
  le : ∀ t a, a < t → a ≤ d t a
  lt : ∀ t a, a < t → d t a < t
  min : ∀ t a b, a < t → a ≤ b → b < t → u t (d t a) ≤ u t b
  step : ∀ t a, a < t → x t a = x (d t a) a ++ [u t (d t a)]
  nil : ∀ t a, ¬ a < t → x t a = []

lemma exists_walk (hW : ∀ t : W, #(Iio t) ≤ #K) [Nonempty K] :
    ∃ (u : W → W → K) (d : W → W → W) (x : W → W → List K), Walk u d x := by
  classical
  have h1 : ∀ t : W, ∃ f : Iio t → K, Function.Injective f := fun t => by
    obtain ⟨f⟩ := Cardinal.le_def _ _ |>.1 (hW t)
    exact ⟨f, f.injective⟩
  choose f hf using h1
  let u : W → W → K := fun t a => if h : a < t then f t ⟨a, h⟩ else Classical.arbitrary K
  have hu : ∀ t a, ∀ h : a < t, u t a = f t ⟨a, h⟩ := fun t a h => dite_eq_left h
  have h2 : ∀ t a : W, ∃ d, a < t → a ≤ d ∧ d < t ∧ ∀ b, a ≤ b → b < t → u t d ≤ u t b := by
    intro t a
    by_cases h : a < t
    · have hne : (u t '' (Ico a t)).Nonempty := ⟨_, a, ⟨le_rfl, h⟩, rfl⟩
      obtain ⟨d, hd, hd'⟩ := (wellFounded_lt (α := K)).min_mem _ hne
      refine ⟨d, fun _ => ⟨hd.1, hd.2, fun b hb hb' => ?_⟩⟩
      rw [hd']
      exact not_lt.1 ((wellFounded_lt (α := K)).not_lt_min _
        (show u t b ∈ u t '' (Ico a t) from ⟨b, ⟨hb, hb'⟩, rfl⟩))
    · exact ⟨a, fun h' => absurd h' h⟩
  choose d hd using h2
  let F : (t : W) → ((s : W) → s < t → W → List K) → W → List K := fun t ih a =>
    if h : a < t then ih (d t a) (hd t a h).2.1 a ++ [u t (d t a)] else []
  let x : W → W → List K := (wellFounded_lt (α := W)).fix F
  have hx : ∀ t, x t = F t (fun s _ => x s) := fun t => (wellFounded_lt (α := W)).fix_eq F t
  refine ⟨u, d, x, ?_, fun t a h => (hd t a h).1, fun t a h => (hd t a h).2.1,
    fun t a b h => (hd t a h).2.2 b, ?_, ?_⟩
  · intro t a b ha hb hab
    rw [hu t a ha, hu t b hb] at hab
    exact congrArg Subtype.val (hf t hab)
  · intro t a h
    rw [hx t]
    exact dite_eq_left h
  · intro t a h
    rw [hx t]
    exact dite_eq_right h

variable {u : W → W → K} {d : W → W → W} {x : W → W → List K}

omit [WellFoundedLT W] [WellFoundedLT K] in
/-- The set of points with number at most `η` is small in size. -/
lemma Walk.card_level (hw : Walk u d x) (hK : ∀ y : K, #(Iic y) ≤ τ) (t : W) (η : K) :
    #{e | e < t ∧ u t e ≤ η} ≤ τ := by
  refine le_trans (mk_le_of_injective
    (f := fun e : {e | e < t ∧ u t e ≤ η} => (⟨u t e, e.2.2⟩ : Iic η)) ?_) (hK η)
  intro a b hab
  exact Subtype.ext (hw.inj t a b a.2.1 b.2.1 (congrArg Subtype.val hab))

omit [WellFoundedLT K] in
/-- Lemma (i): few points have a word with bounded letters. -/
lemma Walk.few (hw : Walk u d x) (hτ : ℵ₀ ≤ τ) (hK : ∀ y : K, #(Iic y) ≤ τ) (η : K) (t : W) :
    #{a | a < t ∧ ∀ v ∈ x t a, v ≤ η} ≤ τ := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have hcov : {a | a < t ∧ ∀ v ∈ x t a, v ≤ η} ⊆
        ⋃ e : {e | e < t ∧ u t e ≤ η}, insert e.1 {a | a < e.1 ∧ ∀ v ∈ x e.1 a, v ≤ η} := by
      rintro a ⟨ha, hv⟩
      rw [hw.step t a ha] at hv
      refine mem_iUnion.2 ⟨⟨d t a, hw.lt t a ha, hv _ (by simp)⟩, ?_⟩
      rcases (hw.le t a ha).eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun v hv' => hv v (by simp [hv'])⟩
    refine (mk_le_mk_of_subset hcov).trans (card_iUnion_le hτ (hw.card_level hK t η) fun e => ?_)
    exact mk_insert_le.trans (Cardinal.add_le_of_le hτ (ih e.1 e.2.1) (one_le_aleph0.trans hτ))

omit [WellFoundedLT K] in
/-- Lemma (ii): on a set which is not small some large letter occurs often. -/
lemma Walk.frequent (hw : Walk u d x) (hτ : ℵ₀ ≤ τ) (hK : ∀ y : K, #(Iic y) ≤ τ) (η : K) (t : W) :
    ∀ H : Set W, (∀ a ∈ H, a < t) → ¬ Sm τ H →
      ∃ ξ, η ≤ ξ ∧ ¬ #{a | a ∈ H ∧ ξ ∈ x t a} ≤ τ := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro H hH hsm
    by_contra hcon
    push Not at hcon
    apply hsm
    have h1 : Sm τ (⋃ e : {e | e < t ∧ u t e ≤ η}, {a | a ∈ H ∧ d t a = e.1}) := by
      refine Sm.iUnion hτ (hw.card_level hK t η) fun e => ?_
      have h2 : Sm τ {a | (a ∈ H ∧ d t a = e.1) ∧ a < e.1} := by
        by_contra h3
        obtain ⟨ξ, hξ1, hξ2⟩ := ih e.1 e.2.1 _ (fun a ha => ha.2) h3
        refine hξ2 ((mk_le_mk_of_subset ?_).trans (hcon ξ hξ1))
        rintro a ⟨⟨⟨ha1, ha2⟩, -⟩, ha3⟩
        refine ⟨ha1, ?_⟩
        rw [hw.step t a (hH a ha1), ha2]
        exact List.mem_append_left _ ha3
      refine (h2.union hτ (sm_of_card hτ (X := {e.1}) ?_)).mono ?_
      · simpa using one_le_aleph0.trans hτ
      · rintro a ⟨ha1, ha2⟩
        have h4 := hw.le t a (hH a ha1)
        rw [ha2] at h4
        rcases h4.eq_or_lt with h | h
        · exact Or.inr h
        · exact Or.inl ⟨⟨ha1, ha2⟩, h⟩
    have h2 : Thin τ {a | a ∈ H ∧ η ≤ u t (d t a)} := by
      rintro a ⟨ha1, ha2⟩
      have hcov : {y | y ∈ {a | a ∈ H ∧ η ≤ u t (d t a)} ∧ y < a} ⊆
          ⋃ ξ : Iic (u t (d t a)), {b | b ∈ H ∧ η ≤ ξ.1 ∧ ξ.1 ∈ x t b} := by
        rintro b ⟨⟨hb1, hb2⟩, hb3⟩
        have hbt := hH b hb1
        have hat := hH a ha1
        refine mem_iUnion.2 ⟨⟨u t (d t b), hw.min t b _ hbt
          (hb3.le.trans (hw.le t a hat)) (hw.lt t a hat)⟩, hb1, hb2, ?_⟩
        rw [hw.step t b hbt]
        simp
      refine (mk_le_mk_of_subset hcov).trans (card_iUnion_le hτ (hK _) fun ξ => ?_)
      by_cases h : η ≤ ξ.1
      · refine (mk_le_mk_of_subset (t := {a | a ∈ H ∧ ξ.1 ∈ x t a}) ?_).trans (hcon ξ.1 h)
        exact fun b hb => ⟨hb.1, hb.2.2⟩
      · have : {b | b ∈ H ∧ η ≤ ξ.1 ∧ ξ.1 ∈ x t b} = ∅ := by
          ext b; simp [h]
        rw [this]; simp
    refine (h1.union hτ (h2.sm hτ)).mono fun a ha => ?_
    rcases le_total (u t (d t a)) η with h | h
    · exact Or.inl (mem_iUnion.2 ⟨⟨d t a, hw.lt t a (hH a ha), h⟩, ha, rfl⟩)
    · exact Or.inr ⟨ha, h⟩

/-- `a` and `a'` are not separated by `E`. -/
def Cell (E : Set W) (a a' : W) : Prop := ∀ e ∈ E, (a ≤ e ↔ a' ≤ e) ∧ (a < e ↔ a' < e)

/-- The words for the columns `s` and `t` have a common initial part and, on each of few convex
pieces, constant final parts. -/
def Comp (τ : Cardinal.{u}) (x : W → W → List K) (s t : W) : Prop :=
  ∃ E : Set W, #E ≤ τ ∧ ∀ a, a < s → a < t → ∃ u v : List K,
    ∀ a', a' < s → a' < t → Cell E a a' → ∃ p, x s a' = p ++ u ∧ x t a' = p ++ v

omit [WellFoundedLT W] [LinearOrder K] [WellFoundedLT K] in
lemma Comp.symm {s t : W} (h : Comp τ x s t) : Comp τ x t s := by
  obtain ⟨E, h1, h2⟩ := h
  refine ⟨E, h1, fun a hs ht => ?_⟩
  obtain ⟨u, v, h3⟩ := h2 a ht hs
  refine ⟨v, u, fun a' hs' ht' hc => ?_⟩
  obtain ⟨p, h4, h5⟩ := h3 a' ht' hs' hc
  exact ⟨p, h5, h4⟩

omit [WellFoundedLT W] [LinearOrder K] [WellFoundedLT K] in
lemma Comp.refl (s : W) : Comp τ x s s :=
  ⟨∅, by simp, fun _ _ _ => ⟨[], [], fun a' _ _ _ => ⟨x s a', by simp, by simp⟩⟩⟩

omit [WellFoundedLT K] in
lemma Walk.comp (hw : Walk u d x) (hτ : ℵ₀ ≤ τ) (hK : ∀ y : K, #(Iic y) ≤ τ) (t : W) :
    ∀ s < t, Comp τ x s t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro s hst
    have hall : ∀ s' t', s' < t → t' < t → Comp τ x s' t' := by
      intro s' t' hs' ht'
      rcases lt_trichotomy s' t' with h | h | h
      · exact ih t' ht' s' h
      · subst h; exact Comp.refl _
      · exact (ih s' hs' t' h).symm
    let D : Set W := {e | e < t ∧ u t e ≤ u t (d t s)}
    have hD : #D ≤ τ := hw.card_level hK t _
    have hDmem : ∀ a, a < s → d t a ∈ D := fun a ha =>
      ⟨hw.lt t a (ha.trans hst), hw.min t a _ (ha.trans hst) (ha.le.trans (hw.le t s hst))
        (hw.lt t s hst)⟩
    have h1 : ∀ e : D, Comp τ x s e.1 := fun e => hall s e.1 hst e.2.1
    choose E hE1 hE2 using h1
    refine ⟨D ∪ ⋃ e : D, E e, ?_, ?_⟩
    · exact (mk_union_le _ _).trans (Cardinal.add_le_of_le hτ hD (card_iUnion_le hτ hD hE1))
    · intro a has hat
      have hdD := hDmem a has
      rcases (hw.le t a hat).eq_or_lt with h | h
      · refine ⟨x s a, x t a, fun a' _ _ hc => ⟨[], ?_⟩⟩
        have h2 := hc (d t a) (Or.inl hdD)
        have h3 : a' = a := by
          have h4 : a' ≤ d t a := h2.1.1 h.le
          have h5 : ¬ a' < d t a := fun h6 => absurd (h2.2.2 h6) (by rw [← h]; exact lt_irrefl _)
          rw [← h] at h4 h5
          exact le_antisymm h4 (not_lt.1 h5)
        subst h3
        simp
      · obtain ⟨u₀, v₀, h2⟩ := hE2 ⟨d t a, hdD⟩ a has h
        refine ⟨u₀, v₀ ++ [u t (d t a)], fun a' has' hat' hc => ?_⟩
        have h3 : a' < d t a := (hc (d t a) (Or.inl hdD)).2.1 h
        have hd' : d t a' = d t a := by
          have h4 : a ≤ d t a' := (hc (d t a') (Or.inl (hDmem a' has'))).1.2 (hw.le t a' hat')
          refine hw.inj t _ _ (hw.lt t a' hat') (hw.lt t a hat) (le_antisymm ?_ ?_)
          · exact hw.min t a' _ hat' h3.le (hw.lt t a hat)
          · exact hw.min t a _ hat h4 (hw.lt t a' hat')
        obtain ⟨p, h5, h6⟩ := h2 a' has' h3 fun e he =>
          hc e (Or.inr (mem_iUnion.2 ⟨⟨d t a, hdD⟩, he⟩))
        refine ⟨p, h5, ?_⟩
        rw [hw.step t a' hat', hd']
        change x (d t a) a' = p ++ v₀ at h6
        rw [h6, List.append_assoc]

lemma list_split {α : Type u} {p₁ u₁ p₂ u₂ : List α} (h : p₁ ++ u₁ = p₂ ++ u₂)
    (hl : u₂.length ≤ u₁.length) : p₂ = p₁ ++ u₁.take (u₁.length - u₂.length) := by
  rcases List.append_eq_append_iff.1 h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
  · rw [h1, h2]
    simp
  · have h3 := congrArg List.length h2
    rw [List.length_append] at h3
    have h4 : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst h4
    simp at h1 h2
    subst h2
    simp [h1]

omit [WellFoundedLT K] in
/-- Synchronisation of `τ` many columns on a set which is not small. -/
lemma Walk.sync (hw : Walk u d x) (hτ : ℵ₀ ≤ τ) (hK : ∀ y : K, #(Iic y) ≤ τ)
    {H T : Set W} (hH : ¬ Sm τ H) (hT : #T ≤ τ) (hTne : T.Nonempty)
    (hHT : ∀ a ∈ H, ∀ t ∈ T, a < t) :
    ∃ A ⊆ H, ¬ Sm τ A ∧ ∃ (p r : W → List K), ∀ a ∈ A, ∀ t ∈ T, x t a = p a ++ r t := by
  classical
  obtain ⟨b, hb⟩ := hTne
  have hcomp : ∀ t : T, Comp τ x b t.1 := by
    intro t
    rcases lt_trichotomy b t.1 with h | h | h
    · exact hw.comp hτ hK _ _ h
    · rw [← h]; exact Comp.refl _
    · exact (hw.comp hτ hK _ _ h).symm
  choose E hE1 hE2 using hcomp
  let E' : Set W := ⋃ t, E t
  have hE' : #E' ≤ τ := card_iUnion_le hτ hT hE1
  -- the cells
  let X : Option (E' ⊕ E') → Set W := fun i =>
    i.elim {a | ∀ e ∈ E', e < a} (Sum.elim (fun e => {a | a < e.1 ∧ ∀ e' ∈ E', a ≤ e' → e.1 ≤ e'})
      (fun e => {e.1}))
  have hX : ∀ i, ∀ a ∈ X i, ∀ a' ∈ X i, Cell E' a a' := by
    rintro (_ | e | e) a ha a' ha' e' he'
    · have h1 : e' < a := ha e' he'
      have h2 : e' < a' := ha' e' he'
      exact ⟨⟨fun h => absurd h h1.not_ge, fun h => absurd h h2.not_ge⟩,
        ⟨fun h => absurd h h1.not_gt, fun h => absurd h h2.not_gt⟩⟩
    · have h1 : a < e.1 := ha.1
      have h2 : a' < e.1 := ha'.1
      exact ⟨⟨fun h => h2.le.trans (ha.2 e' he' h), fun h => h1.le.trans (ha'.2 e' he' h)⟩,
        ⟨fun h => h2.trans_le (ha.2 e' he' h.le), fun h => h1.trans_le (ha'.2 e' he' h.le)⟩⟩
    · have h1 : a = e.1 := ha
      have h2 : a' = e.1 := ha'
      rw [h1, h2]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hXcov : ∀ a, ∃ i, a ∈ X i := by
    intro a
    by_cases h : ∀ e ∈ E', e < a
    · exact ⟨none, h⟩
    · push Not at h
      have hne : {e | e ∈ E' ∧ a ≤ e}.Nonempty := h
      have h1 := (wellFounded_lt (α := W)).min_mem _ hne
      have h2 : ∀ e' ∈ E', a ≤ e' → (wellFounded_lt (α := W)).min _ hne ≤ e' := fun e' he' ha =>
        not_lt.1 ((wellFounded_lt (α := W)).not_lt_min _ (show e' ∈ {e | e ∈ E' ∧ a ≤ e} from ⟨he', ha⟩))
      rcases h1.2.eq_or_lt with h3 | h3
      · exact ⟨some (Sum.inr ⟨_, h1.1⟩), h3⟩
      · exact ⟨some (Sum.inl ⟨_, h1.1⟩), h3, h2⟩
  have hcardι : #(Option (E' ⊕ E')) ≤ τ := by
    rw [mk_option, mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_le_of_le hτ (Cardinal.add_le_of_le hτ hE' hE') (one_le_aleph0.trans hτ)
  obtain ⟨i, hi⟩ : ∃ i, ¬ Sm τ (H ∩ X i) := by
    by_contra hcon
    push Not at hcon
    refine hH ((Sm.iUnion hτ hcardι hcon).mono fun a ha => ?_)
    obtain ⟨i, hi⟩ := hXcov a
    exact mem_iUnion.2 ⟨i, ha, hi⟩
  obtain ⟨N, hN⟩ : ∃ N : ULift.{u} ℕ, ¬ Sm τ {a | a ∈ H ∩ X i ∧ (x b a).length = N.down} := by
    by_contra hcon
    push Not at hcon
    refine hi ((Sm.iUnion hτ (by simpa using hτ) hcon).mono fun a ha => ?_)
    exact mem_iUnion.2 ⟨⟨(x b a).length⟩, ha, rfl⟩
  refine ⟨{a | a ∈ H ∩ X i ∧ (x b a).length = N.down}, fun a ha => ha.1.1, hN, ?_⟩
  have hAne : {a | a ∈ H ∩ X i ∧ (x b a).length = N.down}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hN
    exact hN (sm_of_card hτ (by simp))
  obtain ⟨a₀, ha₀⟩ := hAne
  have h1 : ∀ t : T, ∃ u v : List K, ∀ a, a ∈ {a | a ∈ H ∩ X i ∧ (x b a).length = N.down} →
      ∃ p, x b a = p ++ u ∧ x t.1 a = p ++ v := by
    intro t
    obtain ⟨u, v, h2⟩ := hE2 t a₀ (hHT a₀ ha₀.1.1 b hb) (hHT a₀ ha₀.1.1 t.1 t.2)
    refine ⟨u, v, fun a ha => h2 a (hHT a ha.1.1 b hb) (hHT a ha.1.1 t.1 t.2) fun e he => ?_⟩
    exact hX i a₀ ha₀.1.2 a ha.1.2 e (mem_iUnion.2 ⟨t, he⟩)
  choose u' v' h2 using h1
  -- a comparison with the longest suffix
  have hlen : ∀ t, (u' t).length ≤ N.down := by
    intro t
    obtain ⟨p, h3, -⟩ := h2 t a₀ ha₀
    rw [← ha₀.2, h3, List.length_append]
    omega
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, ∀ t, (u' t).length ≤ (u' t₁).length := by
    by_contra hcon
    push Not at hcon
    have h3 : ∀ n : ℕ, ∃ t, n ≤ (u' t).length := by
      intro n
      induction n with
      | zero => exact ⟨⟨b, hb⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨t', ht'⟩ := hcon t
        exact ⟨t', by omega⟩
    obtain ⟨t, ht⟩ := h3 (N.down + 1)
    have := hlen t
    omega
  have h3 : ∀ a, ∃ p, a ∈ {a | a ∈ H ∩ X i ∧ (x b a).length = N.down} → x b a = p ++ u' t₁ := by
    intro a
    by_cases ha : a ∈ {a | a ∈ H ∩ X i ∧ (x b a).length = N.down}
    · obtain ⟨p, h4, -⟩ := h2 t₁ a ha
      exact ⟨p, fun _ => h4⟩
    · exact ⟨[], fun h => absurd h ha⟩
  choose p hp using h3
  refine ⟨p, fun t => if ht : t ∈ T then
    (u' t₁).take ((u' t₁).length - (u' ⟨t, ht⟩).length) ++ v' ⟨t, ht⟩ else [], ?_⟩
  intro a ha t ht
  obtain ⟨q, h4, h5⟩ := h2 ⟨t, ht⟩ a ha
  have h6 := list_split ((hp a ha).symm.trans h4) (ht₁ _)
  beta_reduce
  rw [dite_eq_left ht, ← List.append_assoc, ← h6]
  exact h5

/-- A set of type `τ⁺ · τ⁺` is not small. -/
lemma not_sm_square (hτ : ℵ₀ ≤ τ) {H : Set W}
    (hH : (succ τ).ord * (succ τ).ord ≤ typeLT H) : ¬ Sm τ H := by
  rintro ⟨ι, hι, C, hC, hcov⟩
  let V := (succ τ).ord.ToType
  have hV : typeLT V = (succ τ).ord := type_toType _
  have h1 : typeLT (V ×ₗ V) = (succ τ).ord * (succ τ).ord := by
    have h := type_prod_lex (α := V) (β := V) (· < ·) (· < ·)
    rw [hV] at h
    exact h
  rw [← h1] at hH
  obtain ⟨g, hg⟩ := exists_strictMono_of_le hH
  have h2 : ∀ i : V, ∃ j : ι, ¬ #{y : V | (g (toLex (i, y)) : W) ∈ C j} ≤ τ := by
    intro i
    by_contra hcon
    push Not at hcon
    have h3 : (Set.univ : Set V) ⊆ ⋃ j, {y : V | (g (toLex (i, y)) : W) ∈ C j} := by
      intro y _
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (g (toLex (i, y))).2)
      exact mem_iUnion.2 ⟨j, hj⟩
    have h4 := (mk_le_mk_of_subset h3).trans (card_iUnion_le hτ hι hcon)
    rw [mk_univ, mk_of_type hV] at h4
    exact absurd h4 (lt_succ τ).not_ge
  choose j hj using h2
  have h3 : ¬ Function.Injective j := by
    intro h
    have h4 := (mk_le_of_injective h).trans hι
    rw [mk_of_type hV] at h4
    exact absurd h4 (lt_succ τ).not_ge
  obtain ⟨i, i', hii', hlt⟩ : ∃ i i', j i = j i' ∧ i < i' := by
    rw [Function.Injective] at h3
    push Not at h3
    obtain ⟨i, i', h4, h5⟩ := h3
    rcases lt_or_gt_of_ne h5 with h | h
    · exact ⟨i, i', h4, h⟩
    · exact ⟨i', i, h4.symm, h⟩
  have hne : {y : V | (g (toLex (i', y)) : W) ∈ C (j i')}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hj i'
    rw [h] at this
    exact this (by simp)
  obtain ⟨y', hy'⟩ := hne
  refine hj i (le_trans ?_ (hC (j i') _ hy'))
  refine mk_le_of_injective (f := fun y : {y : V | (g (toLex (i, y)) : W) ∈ C (j i)} =>
    (⟨(g (toLex (i, y.1)) : W), hii' ▸ y.2, ?_⟩ :
      {z | z ∈ C (j i') ∧ z < (g (toLex (i', y')) : W)})) ?_
  · exact hg (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt))
  · intro y z hyz
    have h3 := Subtype.ext_iff.1 hyz
    have h4 : g (toLex (i, y.1)) = g (toLex (i, z.1)) := Subtype.ext h3
    have h5 := hg.injective h4
    have h6 : (i, y.1) = (i, z.1) := toLex.injective h5
    exact Subtype.ext (Prod.ext_iff.1 h6).2

end

end T1172
