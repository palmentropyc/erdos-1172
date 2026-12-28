import T1172.Main

/-!
Indecomposability of the ordinals needed, and parts (1), (2), (3) of Problem 1172.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

/-- A regular cardinal is not a union of fewer than `κ` smaller sets. -/
lemma indec_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) : Indec κ κ.ord := by
  intro V _ _ ι hι hV f
  by_contra hcon
  push Not at hcon
  have h1 : (Set.univ : Set V) ⊆ ⋃ i, {v | f v = i} := fun v _ => mem_iUnion.2 ⟨f v, rfl⟩
  have h2 : #(⋃ i, {v | f v = i}) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hι).2 fun i => lt_ord.1 (hcon i)
  have h3 : κ ≤ #(Set.univ : Set V) := by
    rw [mk_univ]; exact Cardinal.ord_le.1 hV
  exact absurd (h3.trans (mk_le_mk_of_subset h1)) h2.not_ge

/-- `κ ^ γ → (κ ^ γ)¹_m` for finite `m`, regular `κ` and every ordinal `γ`. -/
lemma indec_opow {κ : Cardinal.{u}} (hκ : κ.IsRegular) (γ : Ordinal.{u}) :
    Indec ℵ₀ (κ.ord ^ γ) := by
  intro V _ _ ι hι
  have hfin : Finite ι := lt_aleph0_iff_finite.1 hι
  have hκ0 : κ.ord ≠ 0 := hκ.ord_pos.ne'
  suffices H : ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V], κ.ord ^ γ ≤ typeLT V →
      ∀ f : V → ι, ∃ i, κ.ord ^ γ ≤ typeLT {v : V | f v = i} from H V
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro V _ _ hV f
    rw [opow_zero] at hV ⊢
    have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [type_eq_zero_of_empty] at hV
      exact absurd hV (by simp)
    obtain ⟨v⟩ := hne
    refine ⟨f v, ?_⟩
    rw [one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
    exact ⟨⟨v, rfl⟩⟩
  | add_one γ ih =>
    intro V _ _ hV f
    set σ := κ.ord ^ γ with hσ
    have h1 : κ.ord ^ (γ + 1) = σ * κ.ord := by rw [opow_add_one]
    rw [h1] at hV ⊢
    have h2 : typeLT (κ.ord.ToType ×ₗ σ.ToType) = σ * κ.ord := by
      have h := type_prod_lex (α := σ.ToType) (β := κ.ord.ToType) (· < ·) (· < ·)
      rw [type_toType, type_toType] at h
      exact h
    rw [← h2] at hV
    obtain ⟨g, hg⟩ := exists_strictMono_of_le hV
    have h3 : ∀ i : κ.ord.ToType, ∃ c : ι, σ ≤ typeLT {x : σ.ToType | f (g (toLex (i, x))) = c} :=
      fun i => ih σ.ToType (type_toType σ).ge (fun x => f (g (toLex (i, x))))
    choose c hc using h3
    obtain ⟨j, hj⟩ := indec_ord hκ κ.ord.ToType ι (hι.trans_le hκ.aleph0_le) (type_toType _).ge c
    refine ⟨j, ?_⟩
    have h4 : ∀ i : κ.ord.ToType, ∃ e : σ.ToType → {x : σ.ToType | f (g (toLex (i, x))) = c i},
        StrictMono e := fun i => exists_strictMono_of_le ((type_toType σ).le.trans (hc i))
    choose e he using h4
    obtain ⟨e', he'⟩ := exists_strictMono_of_le ((type_toType κ.ord).le.trans hj)
    rw [← h2]
    refine le_type_of_strictMono (fun p : κ.ord.ToType ×ₗ σ.ToType =>
      (⟨g (toLex ((e' (ofLex p).1).1, (e (e' (ofLex p).1).1 (ofLex p).2).1)), ?_⟩ :
        {v : V | f v = j})) ?_
    · have h5 := (e (e' (ofLex p).1).1 (ofLex p).2).2
      have h6 := (e' (ofLex p).1).2
      exact Eq.trans h5 h6
    · intro p q hpq
      refine hg ?_
      rw [Prod.Lex.lt_iff] at hpq ⊢
      rcases hpq with h | ⟨h, h'⟩
      · exact Or.inl (he' h)
      · refine Or.inr ⟨by simp [h], ?_⟩
        have : ∀ (i i' : κ.ord.ToType) (x x' : σ.ToType), i = i' → x < x' →
            ((e (e' i).1 x).1 : σ.ToType) < (e (e' i').1 x').1 := by
          rintro i _ x x' rfl hx
          exact he _ hx
        exact this _ _ _ _ h h'
  | limit γ hγ ih =>
    intro V _ _ hV f
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i, ∃ δ < γ, typeLT {v : V | f v = i} < κ.ord ^ δ := by
      intro i
      have h2 := hcon i
      by_contra h3
      push Not at h3
      exact absurd ((opow_le_of_isSuccLimit hκ0 hγ).2 h3) h2.not_ge
    choose δ hδ1 hδ2 using h1
    have hγ0 : 0 < γ := hγ.bot_lt
    obtain ⟨m, hm1, hm2⟩ : ∃ m < γ, ∀ i, δ i ≤ m := by
      rcases isEmpty_or_nonempty ι with he | he
      · exact ⟨0, hγ0, fun i => (he.false i).elim⟩
      · obtain ⟨i₀, hi₀⟩ :=
          Set.Finite.exists_maximalFor δ Set.univ Set.finite_univ Set.univ_nonempty
        refine ⟨δ i₀, hδ1 i₀, fun i => ?_⟩
        rcases le_total (δ i) (δ i₀) with h | h
        · exact h
        · exact hi₀.2 (Set.mem_univ i) h
    obtain ⟨i, hi⟩ := ih m hm1 V ((opow_le_opow_right hκ.ord_pos hm1.le).trans hV) f
    have h3 := (hδ2 i).trans_le (opow_le_opow_right hκ.ord_pos (hm2 i))
    exact absurd hi h3.not_ge

/-- `λ → (κ, γ)²` for every `γ ≤ λ`: an unbalanced form of the Erdős–Rado theorem. -/
theorem arrow_erdos_rado {κ T : Cardinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) {γ : Ordinal.{u}} (hγ : γ ≤ (succ T).ord) :
    Arrow (succ T).ord κ.ord γ := by
  intro r
  have hW : typeLT (succ T).ord.ToType = (succ T).ord := type_toType _
  by_cases h : ∀ H : Set (succ T).ord.ToType, Hom r H → #H < κ
  · obtain ⟨Y, hY1, hY2⟩ := erdos_rado hκ hκT hpow hW r h
    obtain ⟨Z, hZ1, hZ2⟩ := exists_subset_type (hγ.trans (type_of_card hW hY1).ge)
    exact Or.inr ⟨Z, hZ2, hY2.mono hZ1⟩
  · push Not at h
    obtain ⟨H, hH1, hH2⟩ := h
    obtain ⟨Z, hZ1, hZ2⟩ := exists_subset_type (ord_le_type hH2)
    exact Or.inl ⟨Z, hZ2, hH1.mono hZ1⟩

lemma ord_add_le {κ T : Cardinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T) {ν : Ordinal.{u}}
    (hν : ν.card < κ) : κ.ord + ν ≤ (succ T).ord := by
  refine (Ordinal.isPrincipal_add_ord ?_ ?_ ?_).le
  · exact (hκ.aleph0_le.trans hκT).trans (le_succ T)
  · exact ord_lt_ord.2 (lt_succ_iff.2 hκT)
  · exact lt_ord.2 ((hν.trans_le hκT).trans (lt_succ T))

/-- **Theorem B.** `λ → (κ + μ, κ + ν)²` whenever `|μ|, |ν|, |μ|^|ν| < κ`. -/
theorem theoremB {κ T : Cardinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) {μ ν : Ordinal.{u}} (hμ : μ.card < κ) (hν : ν.card < κ)
    (hμν : μ.card ^ ν.card < κ) : Arrow (succ T).ord (κ.ord + μ) (κ.ord + ν) :=
  extension hκ hκT hpow hκ.aleph0_le le_rfl (indec_ord hκ) (ord_lt_ord.2 (lt_succ_iff.2 hκT))
    (lt_ord.2 hμ).le hμ hν hμν (arrow_erdos_rado hκ hκT hpow (ord_add_le hκ hκT hν))

/-- **Theorem A.** `λ → (κ^γ, κ + n)²` implies `λ → (κ^γ + m, κ + n)²`, `m, n < ω`. -/
theorem theoremA {κ T : Cardinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) {γ : Ordinal.{u}} (hγ : κ.ord ^ γ < (succ T).ord) (hγ0 : γ ≠ 0)
    (m n : ℕ) (h : Arrow (succ T).ord (κ.ord ^ γ) (κ.ord + n)) :
    Arrow (succ T).ord (κ.ord ^ γ + m) (κ.ord + n) := by
  refine extension hκ hκT hpow le_rfl hκ.aleph0_le (indec_opow hκ γ) hγ ?_ ?_ ?_ ?_ h
  · calc (m : Ordinal) ≤ κ.ord := (lt_ord.2 (by simpa using hκ.nat_lt m)).le
      _ = κ.ord ^ (1 : Ordinal) := (opow_one _).symm
      _ ≤ κ.ord ^ γ := opow_le_opow_right hκ.ord_pos (one_le_iff_ne_zero.2 hγ0)
  · simp
  · simp
  · simpa using power_lt_aleph0 (natCast_lt_aleph0 (n := m)) (natCast_lt_aleph0 (n := n))

/-! ### The printed statements -/

section GCH

/-- `ℵ₂ ^ ℵ₁ = ℵ₂` etc. under the two instances of GCH that are needed. -/
lemma pow_le_aleph_one (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1) : ∀ σ < ℵ_ 1, ℵ_ 1 ^ σ ≤ ℵ_ (1 : Ordinal.{u}) := by
  intro σ hσ
  have h1 : σ ≤ ℵ₀ := by
    rw [← succ_aleph0] at hσ; exact lt_succ_iff.1 hσ
  calc ℵ_ (1 : Ordinal.{u}) ^ σ ≤ ℵ_ 1 ^ ℵ₀ := power_le_power_left (aleph_pos 1).ne' h1
    _ = (2 ^ ℵ₀) ^ ℵ₀ := by rw [h0]
    _ = ℵ_ 1 := by rw [← power_mul, aleph0_mul_aleph0, h0]
    _ ≤ ℵ_ 1 := le_rfl

lemma succ_aleph_one : succ (ℵ_ (1 : Ordinal.{u})) = ℵ_ 2 := by
  rw [succ_aleph, one_add_one_eq_two]

lemma succ_aleph_two : succ (ℵ_ (2 : Ordinal.{u})) = ℵ_ 3 := by
  rw [succ_aleph, two_add_one_eq_three]

lemma pow_le_aleph_two (h1 : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2) :
    ∀ σ < ℵ_ 2, ℵ_ 2 ^ σ ≤ ℵ_ (2 : Ordinal.{u}) := by
  intro σ hσ
  have h2 : σ ≤ ℵ_ 1 := by
    rw [← succ_aleph_one] at hσ; exact lt_succ_iff.1 hσ
  calc ℵ_ (2 : Ordinal.{u}) ^ σ ≤ ℵ_ 2 ^ ℵ_ 1 := power_le_power_left (aleph_pos 2).ne' h2
    _ = (2 ^ ℵ_ 1) ^ ℵ_ 1 := by rw [h1]
    _ = ℵ_ 2 := by rw [← power_mul, aleph_mul_aleph, max_self, h1]
    _ ≤ ℵ_ 2 := le_rfl

lemma regular_aleph_one : (ℵ_ (1 : Ordinal.{u})).IsRegular := isRegular_aleph_one

lemma regular_aleph_two : (ℵ_ (2 : Ordinal.{u})).IsRegular := by
  rw [← one_add_one_eq_two]; exact isRegular_aleph_add_one 1

lemma aleph_one_lt_two : ℵ_ (1 : Ordinal.{u}) < ℵ_ 2 := by
  rw [← succ_aleph_one]; exact lt_succ _

/-- **Part 1** of Problem 1172: `ω₃ → (ω₂, ω₁ + 2)²`. -/
theorem part1 (h1 : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2) :
    Arrow (ω_ (3 : Ordinal.{u})) (ω_ 2) (ω_ 1 + 2) := by
  have h := arrow_erdos_rado regular_aleph_two le_rfl (pow_le_aleph_two h1)
    (γ := ω_ 1 + 2) (by
      rw [succ_aleph_two, ord_aleph]
      have h2 : ω_ (1 : Ordinal.{u}) < ω_ 3 := omega_lt_omega.2 (by exact_mod_cast (show (1 : ℕ) < 3 by decide))
      have h3 : (2 : Ordinal.{u}) < ω_ 3 :=
        (natCast_lt_omega0 2).trans_le (omega0_le_omega 3)
      exact (Ordinal.isPrincipal_add_omega 3 h2 h3).le)
  rwa [succ_aleph_two, ord_aleph, ord_aleph] at h

/-- **Part 2** of Problem 1172: `ω₃ → (ω₂ + ω₁, ω₂ + ω)²`. -/
theorem part2 (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1) (h1 : (2 : Cardinal.{u}) ^ ℵ_ 1 = ℵ_ 2) :
    Arrow (ω_ (3 : Ordinal.{u})) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  have h := theoremB regular_aleph_two le_rfl (pow_le_aleph_two h1) (μ := ω_ 1) (ν := ω)
    (by rw [card_omega]; exact aleph_one_lt_two)
    (by rw [card_omega0]; exact (aleph0_le_aleph 1).trans_lt aleph_one_lt_two)
    (by
      rw [card_omega, card_omega0]
      refine (pow_le_aleph_one h0 ℵ₀ ?_).trans_lt aleph_one_lt_two
      rw [← succ_aleph0]; exact lt_succ _)
  rwa [succ_aleph_two, ord_aleph, ord_aleph] at h

/-- **Part 3** of Problem 1172, `ω₂ → (ω₁^(ω+2) + 2, ω₁ + 2)²`, from the theorem of Baumgartner,
Hajnal and Todorčević (1993, Theorem 4.1) for `κ = ω₁`, `k = 1`, `n = 2`. -/
theorem part3 (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1)
    (BHT : Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 ^ (ω + 2) + 1) (ω_ 1 + 2)) :
    Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  have hB : Arrow (succ (ℵ_ 1)).ord ((ℵ_ 1).ord ^ (ω + 2)) ((ℵ_ 1).ord + (2 : ℕ)) := by
    rw [succ_aleph_one, ord_aleph, ord_aleph]
    intro r
    rcases BHT r with ⟨H, hH1, hH2⟩ | h
    · obtain ⟨Z, hZ1, hZ2⟩ := exists_subset_type (H := H) (β := ω_ 1 ^ (ω + 2))
        (by rw [hH1]; exact le_self_add)
      exact Or.inl ⟨Z, hZ2, fun a ha b hb => hH2 a (hZ1 ha) b (hZ1 hb)⟩
    · exact Or.inr (by simpa using h)
  have h := theoremA regular_aleph_one le_rfl (pow_le_aleph_one h0) (γ := ω + 2) ?_ (by simp) 2 2 hB
  · rw [succ_aleph_one, ord_aleph, ord_aleph] at h
    simpa using h
  · rw [succ_aleph_one, ord_aleph, ord_aleph]
    have h1 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by exact_mod_cast (show (1 : ℕ) < 2 by decide))
    have h2 : ω < ω_ (2 : Ordinal.{u}) := (omega0_le_omega 1).trans_lt h1
    have h3 : (2 : Ordinal.{u}) < ω_ 2 := (natCast_lt_omega0 2).trans h2
    exact isPrincipal_opow_omega 2 h1 (isPrincipal_add_omega 2 h2 h3)

end GCH

#print axioms part1
#print axioms part2
#print axioms part3
#print axioms extension

end T1172
