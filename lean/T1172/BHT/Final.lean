import T1172.BHT.Step
import Mathlib.Data.W.Cardinal

/-!
The induction, the final construction, and the theorem
`κ⁺ → (κ ^ (ω + 2), κ + 2)²` for regular uncountable `κ` with `κ ^ {<κ} = κ` and `2 ^ κ = κ⁺`.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172
open Nd

section
variable {W K : Type u} [LinearOrder W] [LinearOrder K] [WellFoundedLT W] [WellFoundedLT K]
variable {κ : Cardinal.{u}} {e : W ≃ Nd W K} {r : W → W → Prop}

/-- Trees whose subtrees at the top node have finite, unbounded heights. -/
def W1 (η : Nd W K) : Prop :=
  ∃ d c, η = lim d c ∧ ∀ m : ℕ, ∀ i₀, ∃ i ≥ i₀, ∃ n ≥ m, Ht n (c i)

/-- Trees all of whose subtrees at the top node are of class `W1`. -/
def W2 (η : Nd W K) : Prop := ∃ d c, η = lim d c ∧ ∀ i, W1 (c i)

omit [WellFoundedLT W] in
lemma good_ht (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) (n : ℕ) :
    Good e r κ (Ht n) (fun X η => η.Sm X) := by
  have := nonemptyK hκ hK
  refine ⟨fun η _ => not_sm_univ η, fun η X D _ h1 h2 => exists_of_not_sm h1 h2, ?_⟩
  intro η Y V h1 h2 h3 h4 h5
  obtain ⟨η', -, h6, h7, h8, h9⟩ := restr hκ hK h2 h3
  exact ⟨η', h9 n h1, h6, h7, fun h => h4 (h.mono fun b hb => ⟨hb, h8 _ (h5 b hb)⟩)⟩

/-- The ideal for trees of class `W1`: almost all subtrees of large height are small. -/
def J1 (X : Set W) (η : Nd W K) : Prop :=
  ∀ d c, η = lim d c → ∃ m : ℕ, ∃ i₀, ∀ i ≥ i₀, ∀ n ≥ m, Ht n (c i) → (c i).Sm X

lemma good_w1 (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord) :
    Good e r κ (W1 (W := W) (K := K)) J1 := by
  have := nonemptyK hκ hK
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨d, c, rfl, hc⟩ h
    obtain ⟨m, i₀, h1⟩ := h d c rfl
    obtain ⟨i, hi, n, hn, h2⟩ := hc m i₀
    exact not_sm_univ _ (h1 i hi n hn h2)
  · rintro _ X D ⟨d, c, rfl, hc⟩ h1 ⟨i₁, h2⟩
    have h3 : ∃ i ≥ i₁, ¬ (c i).Sm X := by
      by_contra hcon
      push Not at hcon
      refine h1 fun d' c' h => ?_
      cases h
      exact ⟨0, i₁, fun i hi _ _ _ => hcon i hi⟩
    obtain ⟨i, hi, h4⟩ := h3
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_of_not_sm h4 (h2 i hi)
    exact ⟨w, hw1, hw2, mem_insert_of_mem _ (mem_iUnion.2 ⟨i, hw3⟩)⟩
  · rintro _ Y V ⟨d, c, rfl, hc⟩ hη hY hV hb
    -- one bound `m` for many `b`
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ¬ NS κ {b ∈ V | ∃ i₀, ∀ i ≥ i₀, ∀ n ≥ m, Ht n (c i) →
        (c i).Sm (Bl r b ∩ Y)} := by
      by_contra hcon
      push Not at hcon
      refine hV ((thin_iUnion_nat hκ hW hcon).mono fun b hbV => ?_)
      obtain ⟨m, hm⟩ := hb b hbV d c rfl
      exact mem_iUnion.2 ⟨m, hbV, hm⟩
    have hpos : ∀ m : ℕ, ∀ i₀, ∃ i, i₀ ≤ i ∧ ∃ n ≥ m, Ht n (c i) ∧ ¬ (c i).Sm Y := by
      intro m i₀
      by_contra hcon
      push Not at hcon
      refine hY fun d' c' h => ?_
      cases h
      exact ⟨m, i₀, fun i hi n hn h => hcon i hi n hn h⟩
    obtain ⟨h, hh⟩ := exists_book hκ hK (β := ULift.{u} ℕ) (by simpa using hκ.aleph0_le)
    obtain ⟨φ, hφ, hφ'⟩ := exists_strictMono_seq hκ hK
      (fun i j => ∃ n ≥ max m (h i).down, Ht n (c j) ∧ ¬ (c j).Sm Y)
      (fun i b => hpos _ b)
    choose n hn1 hn2 hn3 using hφ'
    choose c' h1 h2 h3 h4 h5 using fun i => restr hκ hK (hη.2.1 (φ i)) (hn3 i)
    refine ⟨lim d c', ⟨d, c', rfl, fun m' i₀ => ?_⟩, hη.sub hφ h1 h2 h3, tops_sub h3, ?_⟩
    · obtain ⟨i, hi, hi'⟩ := hh ⟨m'⟩ i₀
      refine ⟨i, hi.le, n i, ?_, h5 i _ (hn2 i)⟩
      have h6 := (le_max_right _ _).trans (hn1 i)
      rwa [hi'] at h6
    · refine fun hthin => hm (hthin.mono ?_)
      rintro b ⟨hbV, i₀, hi₀⟩
      refine ⟨hbV, i₀, fun i hi => h4 i _ ?_⟩
      exact hi₀ (φ i) (le_trans hi (le_of_strictMonoK hφ i)) (n i)
        ((le_max_left _ _).trans (hn1 i)) (hn2 i)

/-- From trees at the points of a set to `PB`. -/
lemma pb_step (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord)
    (hblue : ∀ Z : Set W, Hom (fun x y => ¬ r x y) Z → ¬ κ.ord + 2 ≤ typeLT Z)
    (hred : ∀ Z : Set W, Hom r Z → NS κ Z)
    {C : ℕ → Nd W K → Prop} (hC : ∀ n, PB e r κ (C n)) (h : K → ℕ)
    {C' : Nd W K → Prop} {J : Set W → Nd W K → Prop} (hJ : Good e r κ C' J)
    (hCC : ∀ d c, (∀ i, C (h i) (c i)) → C' (lim d c)) : PB e r κ C' := by
  classical
  intro T hT
  let P : W → (K → Nd W K) → Prop := fun d c =>
    WF e r (lim d c) ∧ (∀ i, C (h i) (c i)) ∧ (lim d c).tops ⊆ T
  have h1 : ¬ NS κ {d ∈ T | ∃ c, P d c} := by
    intro h2
    refine hT ((thin_union hκ hW h2 (thin_union hκ hW (thin_not_clp hκ hW hK e)
      (stepA hκ hW hK hC h T))).mono fun d hd => ?_)
    by_cases h3 : ∃ c, P d c
    · exact Or.inl ⟨hd, h3⟩
    · by_cases h4 : Clp e d
      · exact Or.inr (Or.inr ⟨hd, h4, h3⟩)
      · exact Or.inr (Or.inl h4)
  let H : W → Nd W K := fun d => if hd : ∃ c, P d c then lim d hd.choose else leaf d
  have hH : ∀ d ∈ {d ∈ T | ∃ c, P d c}, C' (H d) ∧ WF e r (H d) ∧ (H d).top = d ∧
      (H d).tops ⊆ T := by
    rintro d ⟨-, hd⟩
    have h2 : H d = lim d hd.choose := dite_eq_left hd
    rw [h2]
    exact ⟨hCC _ _ hd.choose_spec.2.1, hd.choose_spec.1, rfl, hd.choose_spec.2.2⟩
  obtain ⟨η, h2, h3, h4, h5⟩ := stepB hκ hW hK hblue hred hJ h1 hH
  exact ⟨η, h2, h3, h4, fun h6 => h5 (h6.mono fun b hb => ⟨hb.1.1, hb.2⟩)⟩

/-- There is a well-formed tree of class `W2`. -/
lemma exists_w2 (hκ : κ.IsRegular) (hpow : ∀ σ < κ, κ ^ σ ≤ κ) (hW : typeLT W = (succ κ).ord)
    (hK : typeLT K = κ.ord)
    (hblue : ∀ Z : Set W, Hom (fun x y => ¬ r x y) Z → ¬ κ.ord + 2 ≤ typeLT Z)
    (hred : ∀ Z : Set W, Hom r Z → NS κ Z) :
    ∃ N : Nd W K, WF e r N ∧ W2 N := by
  have hfin : ∀ n, PB e r κ (Ht n) := by
    intro n
    induction n with
    | zero => exact pb_zero hκ hW hK hblue
    | succ n ih =>
      exact pb_step hκ hW hK hblue hred (C := fun _ => Ht n) (fun _ => ih) (fun _ => 0)
        (good_ht hκ hK (n + 1)) fun d c hc => hc
  have hw1 : PB e r κ W1 := by
    obtain ⟨h, hh⟩ := exists_book hκ hK (β := ULift.{u} ℕ) (by simpa using hκ.aleph0_le)
    refine pb_step hκ hW hK hblue hred (C := Ht) hfin (fun i => (h i).down)
      (good_w1 hκ hW hK) fun d c hc => ⟨d, c, rfl, fun m i₀ => ?_⟩
    obtain ⟨i, hi, hi'⟩ := hh ⟨m⟩ i₀
    exact ⟨i, hi.le, (h i).down, by rw [hi'], hc i⟩
  have h1 := stepA hκ hW hK (fun _ : ℕ => hw1) (fun _ => 0) (Set.univ : Set W)
  by_contra hcon
  refine not_thin_univ hκ hpow hW ((thin_union hκ hW h1 (thin_not_clp hκ hW hK e)).mono
    fun d _ => ?_)
  by_cases h4 : Clp e d
  · refine Or.inl ⟨mem_univ d, h4, ?_⟩
    rintro ⟨c, hc1, hc2, -⟩
    exact hcon ⟨_, hc1, d, c, rfl, hc2⟩
  · exact Or.inr h4

/-! ### The final construction -/

/-- The relation kept between any two chosen subtrees. -/
def Inv (e : W ≃ Nd W K) (r : W → W → Prop) (u v : Nd W K) : Prop :=
  (u.top < v.top → Str e r v.top u) ∧ (v.top < u.top → Str e r u.top v)

omit [WellFoundedLT W] [WellFoundedLT K] in
lemma Inv.symm {u v : Nd W K} (h : Inv e r u v) : Inv e r v u := ⟨h.2, h.1⟩

omit [WellFoundedLT W] [WellFoundedLT K] in
lemma Inv.refl (u : Nd W K) : Inv e r u u :=
  ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

omit [WellFoundedLT W] [WellFoundedLT K] in
/-- Almost every subtree of a chosen tree can be chosen as well. -/
lemma inv_child [Nonempty K] {u : Nd W K} {d : W} {c : K → Nd W K} (hu : WF e r u) (hd : WF e r (lim d c))
    (h : Inv e r u (lim d c)) : ∃ i₀, ∀ i ≥ i₀, Inv e r u (c i) := by
  rcases lt_trichotomy u.top d with h1 | h1 | h1
  · obtain ⟨l, hl, h2, h3⟩ := h.1 h1
    obtain ⟨i₀, hi₀⟩ := hd.2.2.2.2.2 l hl
    obtain ⟨i₁, hi₁⟩ := hd.2.2.2.2.2 _ h1
    refine ⟨max i₀ i₁, fun i hi => ⟨fun _ => ?_, fun h4 => ?_⟩⟩
    · have h5 := hi₀ i ((le_max_left _ _).trans hi)
      exact ⟨l, h5.1, h2, h5.2.2 h3⟩
    · exact absurd h4 (hi₁ i ((le_max_right _ _).trans hi)).1.not_gt
  · refine ⟨Classical.arbitrary K, fun i _ => ⟨fun h4 => ?_, fun _ => ?_⟩⟩
    · exact absurd (h4.trans (hd.2.2.1 i)) (h1 ▸ lt_irrefl _)
    · rw [h1]; exact hd.2.2.2.2.1 i
  · obtain ⟨l, hl, h2, h3⟩ := h.2 h1
    generalize hel : e l = ζ at h2 h3
    cases h2 with
    | lim _ _ c₀ φ hφ h4 =>
      obtain ⟨i₀, hi₀⟩ := h3
      refine ⟨i₀, fun i hi => ⟨fun h5 => ?_, fun _ => ?_⟩⟩
      · exact absurd ((h5.trans (hd.2.2.1 i)).trans h1) (lt_irrefl _)
      · refine ⟨e.symm (c₀ (φ i)), hu.clp.2 l hl d c₀ hel (φ i), ?_, ?_⟩
        · rw [Equiv.apply_symm_apply]; exact h4 i
        · rw [Equiv.apply_symm_apply]; exact hi₀ (φ i) (le_trans hi (hφ i))

omit [WellFoundedLT W] in
/-- Choice of `κ` many subtrees, any two of which satisfy `Inv`, such that cofinally many
subtrees of every chosen tree are chosen. -/
lemma fusion (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) {N : Nd W K} (hN : WF e r N) :
    ∃ s : K → Nd W K, (∀ k, WF e r (s k)) ∧ (∃ k, s k = N) ∧ (∀ k k', Inv e r (s k) (s k')) ∧
      ∀ k d c, s k = lim d c → ∀ (m : ℕ) (b : K), ∃ i ≥ b, (∃ k', s k' = c i) ∧
        ((∀ i₀, ∃ i ≥ i₀, ∃ n ≥ m, Ht n (c i)) → ∃ n ≥ m, Ht n (c i)) := by
  have hne := nonemptyK hκ hK
  have : Nonempty (Nd W K) := ⟨N⟩
  obtain ⟨σ, hσ⟩ := exists_book hκ hK (β := K × (ULift.{u} ℕ × K)) (by
    simp only [mk_prod, Cardinal.lift_id, mk_of_type' hK]
    refine (mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)).trans
      ((mul_le_mul' le_rfl (mul_eq_self hκ.aleph0_le).le).trans (mul_eq_self hκ.aleph0_le).le)
    simpa using hκ.aleph0_le)
  obtain ⟨s, hs⟩ := exists_rec (K := K) (X := Nd W K)
    (fun k f x => WF e r x ∧ Inv e r N x ∧ (∀ j < k, Inv e r (f j) x) ∧
      (∀ d c, (σ k).1 < k → f (σ k).1 = lim d c → ∃ i ≥ (σ k).2.2, x = c i ∧
        ((∀ i₀, ∃ i ≥ i₀, ∃ n ≥ (σ k).2.1.down, Ht n (c i)) →
          ∃ n ≥ (σ k).2.1.down, Ht n (c i))) ∧
      ((¬ ∃ d c, (σ k).1 < k ∧ f (σ k).1 = lim d c) → x = N))
    (by
      rintro k f g x hfg ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun j hj => by rw [← hfg j hj]; exact h3 j hj, fun d c h6 h7 => ?_,
        fun h6 => h5 ?_⟩
      · rw [← hfg _ h6] at h7; exact h4 d c h6 h7
      · rintro ⟨d, c, h7, h8⟩
        rw [hfg _ h7] at h8
        exact h6 ⟨d, c, h7, h8⟩)
    (by
      intro k f hf
      by_cases hcase : ∃ d c, (σ k).1 < k ∧ f (σ k).1 = lim d c
      · obtain ⟨d, c, h1, h2⟩ := hcase
        have h3 : WF e r (lim d c) := h2 ▸ (hf _ h1).1
        have h4 : ∀ j : Iio k, ∃ i₀, ∀ i ≥ i₀, Inv e r (f j) (c i) := by
          intro j
          refine inv_child (hf j j.2).1 h3 ?_
          rw [← h2]
          rcases lt_trichotomy (j : K) (σ k).1 with h5 | h5 | h5
          · exact (hf _ h1).2.2.1 j h5
          · rw [h5]; exact Inv.refl _
          · exact ((hf j j.2).2.2.1 _ h5).symm
        choose i₀ hi₀ using h4
        obtain ⟨b, hb⟩ := boundedF hκ hK (mk_Iio_lt' hK k) i₀
        obtain ⟨i₁, hi₁⟩ := inv_child hN h3 (h2 ▸ (hf _ h1).2.1)
        obtain ⟨i, hi, hi'⟩ : ∃ i ≥ max (max b i₁) (σ k).2.2,
            ((∀ i₀, ∃ i ≥ i₀, ∃ n ≥ (σ k).2.1.down, Ht n (c i)) →
              ∃ n ≥ (σ k).2.1.down, Ht n (c i)) := by
          by_cases h5 : ∀ i₀, ∃ i ≥ i₀, ∃ n ≥ (σ k).2.1.down, Ht n (c i)
          · obtain ⟨i, hi, h6⟩ := h5 (max (max b i₁) (σ k).2.2)
            exact ⟨i, hi, fun _ => h6⟩
          · exact ⟨_, le_rfl, fun h6 => absurd h6 h5⟩
        have hib : b ≤ i := ((le_max_left _ _).trans (le_max_left _ _)).trans hi
        have hi1 : i₁ ≤ i := ((le_max_right _ _).trans (le_max_left _ _)).trans hi
        refine ⟨c i, h3.2.1 i, hi₁ i hi1, fun j hj => hi₀ ⟨j, hj⟩ i ((hb ⟨j, hj⟩).le.trans hib),
          fun d' c' _ h6 => ?_, fun h6 => absurd ⟨d, c, h1, h2⟩ h6⟩
        rw [h2] at h6
        cases h6
        exact ⟨i, (le_max_right _ _).trans hi, rfl, hi'⟩
      · exact ⟨N, hN, Inv.refl _, fun j hj => (hf j hj).2.1.symm,
          fun d c h1 h2 => absurd ⟨d, c, h1, h2⟩ hcase, fun _ => rfl⟩)
  refine ⟨s, fun k => (hs k).1, ?_, fun k k' => ?_, fun k d c hk m b => ?_⟩
  · -- the first chosen tree is `N`
    let k₀ := (wellFounded_lt (α := K)).min Set.univ Set.univ_nonempty
    refine ⟨k₀, (hs k₀).2.2.2.2 ?_⟩
    rintro ⟨-, -, h, -⟩
    exact (wellFounded_lt (α := K)).not_lt_min _ (mem_univ _) h
  · rcases lt_trichotomy k k' with h | h | h
    · exact (hs k').2.2.1 k h
    · rw [h]; exact Inv.refl _
    · exact ((hs k).2.2.1 k' h).symm
  · obtain ⟨k', hk', h1⟩ := hσ (k, (⟨m⟩, b)) k
    have h2 := (hs k').2.2.2.1 d c (by rw [h1]; exact hk') (by rw [h1]; exact hk)
    rw [h1] at h2
    obtain ⟨i, hi, h3, h4⟩ := h2
    exact ⟨i, hi, ⟨k', h3⟩, h4⟩

end

lemma mul_le_of_forall {ρ o x : Ordinal.{u}} (h : ∀ o' < o, ρ * (o' + 1) ≤ x) : ρ * o ≤ x := by
  by_cases hρ : ρ = 0
  · rw [hρ, zero_mul]; exact bot_le
  by_contra hcon
  push Not at hcon
  have h1 := h _ ((Ordinal.lt_mul_iff_div_lt hρ).1 hcon)
  have h2 := Ordinal.lt_mul_succ_div x hρ
  rw [Order.succ_eq_add_one] at h2
  exact absurd h1 h2.not_ge

section
variable {W K : Type u} [LinearOrder W] [LinearOrder K] [WellFoundedLT W] [WellFoundedLT K]
variable {κ : Cardinal.{u}} {e : W ≃ Nd W K} {r : W → W → Prop}

/-- The type of a sum of `κ` consecutive sets. -/
lemma type_mul_le (hκ : κ.IsRegular) (hK : typeLT K = κ.ord) {A : K → Set W}
    (hA : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) {ρ : Ordinal.{u}}
    (h : ∀ b, ∃ b', ρ ≤ typeLT ↥(⋃ i ∈ Ico b b', A i)) : ρ * κ.ord ≤ typeLT ↥(⋃ i, A i) := by
  have h1 : ∀ k : K, ∃ b, ρ * (typeLT (Iio k) + 1) ≤ typeLT ↥(⋃ i ∈ Iio b, A i) := by
    intro k
    induction k using (wellFounded_lt (α := K)).induction with
    | _ k ih =>
      choose f hf using fun j : Iio k => ih j j.2
      obtain ⟨b, hb⟩ := boundedF hκ hK (mk_Iio_lt' hK k) f
      have h2 : ρ * typeLT (Iio k) ≤ typeLT ↥(⋃ i ∈ Iio b, A i) := by
        refine mul_le_of_forall fun o ho => ?_
        obtain ⟨j, hj⟩ := exists_Iio_type (W := K) (ho.trans (type_Iio_lt k))
        have hjk : j < k := by
          by_contra h3
          rcases eq_or_lt_of_le (not_lt.1 h3) with h4 | h4
          · rw [h4, hj] at ho; exact ho.false
          · have h5 := type_Iio_lt_Iio h4
            rw [hj] at h5
            exact absurd h5 ho.not_gt
        rw [← hj]
        refine (hf ⟨j, hjk⟩).trans (type_mono ?_)
        exact biUnion_subset_biUnion_left fun i hi => (mem_Iio.1 hi).trans (hb ⟨j, hjk⟩)
      obtain ⟨b', hb'⟩ := h b
      refine ⟨max b b', ?_⟩
      rw [mul_add_one]
      refine (add_le_type_union ?_ h2 hb').trans (type_mono ?_)
      · intro x hx y hy
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        exact hA i j ((mem_Iio.1 hi).trans_le hj.1) x hx y hy
      · refine union_subset ?_ ?_
        · exact biUnion_subset_biUnion_left fun i hi => (mem_Iio.1 hi).trans_le (le_max_left _ _)
        · exact biUnion_subset_biUnion_left fun i hi => hi.2.trans_le (le_max_right _ _)
  refine mul_le_of_forall fun o ho => ?_
  rw [← hK] at ho
  obtain ⟨j, hj⟩ := exists_Iio_type (W := K) ho
  obtain ⟨b, hb⟩ := h1 j
  rw [← hj]
  exact hb.trans (type_mono (iUnion₂_subset fun i _ => subset_iUnion A i))

/-- From a well-formed tree of class `W2` to a homogeneous set of type `κ ^ (ω + 2)`. -/
lemma exists_red (hκ : κ.IsRegular) (hκ1 : ℵ₀ < κ) (hK : typeLT K = κ.ord) {N : Nd W K}
    (hN : WF e r N) (hN2 : W2 N) :
    ∃ Z : Set W, Hom r Z ∧ κ.ord ^ (ω + 2) ≤ typeLT Z := by
  obtain ⟨s, hs1, ⟨k₀, hk₀⟩, hs2, hs3⟩ := fusion hκ hK hN
  let Λ : Set W := {x | ∃ k, s k = leaf x}
  have hΛ : Hom r Λ := by
    rintro x ⟨k, hk⟩ y ⟨k', hk'⟩ hxy
    have h1 := hs2 k k'
    rw [hk, hk'] at h1
    exact ro_leaf.1 (h1.1 hxy).ro
  have hord : ∀ k d c, s k = lim d c → ∀ i j, i < j → ∀ x ∈ Λ ∩ (c i).tops,
      ∀ y ∈ Λ ∩ (c j).tops, x < y := by
    intro k d c hk i j hij x hx y hy
    have h1 : WF e r (lim d c) := hk ▸ hs1 k
    exact ((h1.2.1 i).le_top x hx.2).trans_lt (h1.2.2.2.1 i j hij y hy.2)
  have hstep : ∀ k d c, s k = lim d c → ∀ ρ : Ordinal.{u},
      (∀ b, ∃ b', ρ ≤ typeLT ↥(⋃ i ∈ Ico b b', Λ ∩ (c i).tops)) →
      ρ * κ.ord ≤ typeLT ↥(Λ ∩ (s k).tops) := by
    intro k d c hk ρ h
    refine (type_mul_le hκ hK (hord k d c hk) h).trans (type_mono ?_)
    refine iUnion_subset fun i x hx => ⟨hx.1, ?_⟩
    rw [hk]
    exact mem_insert_of_mem _ (mem_iUnion.2 ⟨i, hx.2⟩)
  have hone : ∀ (c : K → Nd W K) (ρ : Ordinal.{u}) (b i : K), b ≤ i →
      ρ ≤ typeLT ↥(Λ ∩ (c i).tops) →
      ∃ b', ρ ≤ typeLT ↥(⋃ i ∈ Ico b b', Λ ∩ (c i).tops) := by
    intro c ρ b i hbi h
    obtain ⟨b', hb'⟩ := exists_gtK hκ hK i
    exact ⟨b', h.trans (type_mono fun x hx => mem_iUnion₂.2 ⟨i, ⟨hbi, hb'⟩, hx⟩)⟩
  have hfin : ∀ (n : ℕ) k, Ht n (s k) → κ.ord ^ (n : Ordinal.{u}) ≤ typeLT ↥(Λ ∩ (s k).tops) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      cases hsk : s k with
      | lim d c => rw [hsk] at hk; exact hk.elim
      | leaf x =>
        rw [Nat.cast_zero, opow_zero, one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
        exact ⟨⟨x, ⟨k, hsk⟩, mem_singleton x⟩⟩
    | succ n ih =>
      intro k hk
      cases hsk : s k with
      | leaf x => rw [hsk] at hk; exact hk.elim
      | lim d c =>
        rw [hsk] at hk
        rw [Nat.cast_succ, opow_add_one, ← hsk]
        refine hstep k d c hsk _ fun b => ?_
        obtain ⟨i, hi, ⟨k', hk'⟩, -⟩ := hs3 k d c hsk 0 b
        refine hone c _ b i hi ?_
        rw [← hk']
        exact ih k' (hk' ▸ hk i)
  have hw1 : ∀ k, W1 (s k) → κ.ord ^ (ω + 1) ≤ typeLT ↥(Λ ∩ (s k).tops) := by
    rintro k ⟨d, c, hsk, hc⟩
    rw [opow_add_one]
    refine hstep k d c hsk _ fun b => ?_
    have h1 : ∀ m : ℕ, ∃ i ≥ b, κ.ord ^ (m : Ordinal.{u}) ≤ typeLT ↥(Λ ∩ (c i).tops) := by
      intro m
      obtain ⟨i, hi, ⟨k', hk'⟩, h2⟩ := hs3 k d c hsk m b
      obtain ⟨n, hn, h3⟩ := h2 (hc m)
      refine ⟨i, hi, ?_⟩
      rw [← hk']
      refine (opow_le_opow_right hκ.ord_pos (by exact_mod_cast hn)).trans (hfin n k' (hk' ▸ h3))
    choose i hi1 hi2 using h1
    obtain ⟨b', hb'⟩ := boundedK hκ hK (Set.range i)
      ((Set.countable_range i).le_aleph0.trans_lt hκ1)
    refine ⟨b', (opow_le_of_isSuccLimit hκ.ord_pos.ne' isSuccLimit_omega0).2 fun δ hδ => ?_⟩
    obtain ⟨m, rfl⟩ := lt_omega0.1 hδ
    exact (hi2 m).trans (type_mono fun x hx =>
      mem_iUnion₂.2 ⟨i m, ⟨hi1 m, hb' _ ⟨m, rfl⟩⟩, hx⟩)
  obtain ⟨d, c, hNc, hc⟩ := hN2
  refine ⟨Λ, hΛ, ?_⟩
  have h2 : (ω + 2 : Ordinal.{u}) = ω + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  rw [h2, opow_add_one]
  refine (hstep k₀ d c (hk₀.trans hNc) _ fun b => ?_).trans (type_mono inter_subset_left)
  obtain ⟨i, hi, ⟨k', hk'⟩, -⟩ := hs3 k₀ d c (hk₀.trans hNc) 0 b
  refine hone c _ b i hi ?_
  rw [← hk']
  exact hw1 k' (hk' ▸ hc i)

end

/-- The number of trees. -/
lemma mk_Nd {W K : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hGCH : 2 ^ κ = succ κ)
    (hW : #W = succ κ) (hK : #K = κ) : #(Nd W K) = #W := by
  apply le_antisymm
  · let β : W ⊕ W → Type u := fun a => Sum.elim (fun _ => PEmpty) (fun _ => K) a
    let f : Nd W K → WType β := fun η => Nd.rec (motive := fun _ => WType β)
      (fun x => ⟨Sum.inl x, PEmpty.elim⟩) (fun d _ ih => ⟨Sum.inr d, ih⟩) η
    have hf : Function.Injective f := by
      intro η
      induction η with
      | leaf x =>
        intro η' h
        cases η' with
        | leaf y =>
          have h1 := (WType.mk.inj h).1
          rw [Sum.inl.inj h1]
        | lim d c =>
          have h1 := (WType.mk.inj h).1
          cases h1
      | lim d c ih =>
        intro η' h
        cases η' with
        | leaf y =>
          have h1 := (WType.mk.inj h).1
          cases h1
        | lim d' c' =>
          obtain ⟨h1, h2⟩ := WType.mk.inj h
          cases Sum.inr.inj h1
          have h3 := eq_of_heq h2
          congr 1
          funext i
          exact ih i (congrFun h3 i)
    refine (mk_le_of_injective hf).trans (WType.cardinalMk_le_of_le ?_)
    have h1 : ∀ a : W ⊕ W, #W ^ #(β a) ≤ #W := by
      have hWpos : 1 ≤ #W := by
        rw [hW]; exact one_le_aleph0.trans (hκ.trans (le_succ κ))
      rintro (x | x)
      · have : #(β (Sum.inl x)) = 0 := mk_eq_zero PEmpty
        rw [this, power_zero]; exact hWpos
      · have : #(β (Sum.inr x)) = κ := hK
        rw [this, hW, ← hGCH, ← power_mul, mul_eq_self hκ]
    refine (sum_le_sum _ _ h1).trans ?_
    rw [sum_const, mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have h2 : ℵ₀ ≤ #W := by rw [hW]; exact hκ.trans (le_succ κ)
    rw [Cardinal.add_eq_self h2, mul_eq_self h2]
  · exact mk_le_of_injective (f := Nd.leaf) fun x y h => Nd.leaf.inj h

/-- **Theorem of Baumgartner, Hajnal and Todorčević for two colours**, under
`κ ^ {<κ} = κ` and `2 ^ κ = κ⁺`: `κ⁺ → (κ ^ (ω + 2), κ + 2)²`. -/
theorem bht {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ1 : ℵ₀ < κ) (hpow : ∀ σ < κ, κ ^ σ ≤ κ)
    (hGCH : 2 ^ κ = succ κ) (hρ : κ.ord ^ (ω + 2) ≤ (succ κ).ord) :
    Arrow (succ κ).ord (κ.ord ^ (ω + 2)) (κ.ord + 2) := by
  intro r
  by_contra hcon
  push Not at hcon
  obtain ⟨hno1, hno2⟩ := hcon
  have hW : typeLT (succ κ).ord.ToType = (succ κ).ord := type_toType _
  have hK : typeLT κ.ord.ToType = κ.ord := type_toType _
  have hblue : ∀ Z : Set (succ κ).ord.ToType, Hom (fun x y => ¬ r x y) Z →
      ¬ κ.ord + 2 ≤ typeLT Z := by
    intro Z hZ h
    obtain ⟨Z', h1, h2⟩ := exists_subset_type h
    obtain ⟨a, ha, b, hb, hab, h3⟩ := hno2 Z' h2
    exact hZ a (h1 ha) b (h1 hb) hab h3
  have hred' : ∀ Z : Set (succ κ).ord.ToType, Hom r Z → ¬ κ.ord ^ (ω + 2) ≤ typeLT Z := by
    intro Z hZ h
    obtain ⟨Z', h1, h2⟩ := exists_subset_type h
    obtain ⟨a, ha, b, hb, hab, h3⟩ := hno1 Z' h2
    exact h3 (hZ a (h1 ha) b (h1 hb) hab)
  have hred : ∀ Z : Set (succ κ).ord.ToType, Hom r Z → NS κ Z := by
    intro Z hZ
    by_contra h
    exact hred' Z hZ (hρ.trans (type_of_card hW (nonthin_card hκ hW h)).ge)
  have h1 := mk_Nd (W := (succ κ).ord.ToType) (K := κ.ord.ToType) hκ.aleph0_le hGCH
    (by simp) (by simp)
  obtain ⟨e⟩ := Cardinal.eq.1 h1.symm
  obtain ⟨N, hN1, hN2⟩ := exists_w2 (e := e) (r := r) hκ hpow hW hK hblue hred
  obtain ⟨Z, hZ1, hZ2⟩ := exists_red hκ hκ1 hK hN1 hN2
  exact hred' Z hZ1 hZ2

/-- Part (3) of Problem 1172 without the hypothesis `BHT`. Two earlier Lean proofs of this statement
exist (tokengr1nder; lefttosolve2/open-math-agents). -/
theorem part3_gch (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1) (h1 : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2) :
    Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  have h4 : (ℵ_ (1 : Ordinal.{u})).ord ^ (ω + 2) < (succ (ℵ_ (1 : Ordinal.{u}))).ord := by
    rw [succ_aleph_one, ord_aleph, ord_aleph]
    have h1 : ω_ (1 : Ordinal.{u}) < ω_ 2 :=
      omega_lt_omega.2 (by exact_mod_cast (show (1 : ℕ) < 2 by decide))
    have h2 : ω < ω_ (2 : Ordinal.{u}) := (omega0_le_omega 1).trans_lt h1
    have h3 : (2 : Ordinal.{u}) < ω_ 2 := (natCast_lt_omega0 2).trans h2
    exact isPrincipal_opow_omega 2 h1 (isPrincipal_add_omega 2 h2 h3)
  have hB := bht (κ := ℵ_ (1 : Ordinal.{u})) regular_aleph_one
    (by rw [← succ_aleph0]; exact lt_succ _) (pow_le_aleph_one h0)
    (by rw [h1, succ_aleph_one]) h4.le
  have hA := theoremA regular_aleph_one le_rfl (pow_le_aleph_one h0) (γ := ω + 2) h4 (by simp)
    2 2 (by simpa using hB)
  rw [succ_aleph_one, ord_aleph, ord_aleph] at hA
  simpa using hA

#print axioms bht
#print axioms part3_gch

end T1172
