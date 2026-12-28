import T1172.Basic

/-!
The unbalanced Erdős–Rado theorem and the extension theorem
`λ → (ρ, κ + ν)²  ⟹  λ → (ρ + μ, κ + ν)²`.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

/-- `r` for the pair `{b, d}`, whichever of the two is smaller. -/
def Adj {W : Type u} [LinearOrder W] (r : W → W → Prop) (b d : W) : Prop :=
  (b < d → r b d) ∧ (d < b → r d b)

/-- `ρ → (ρ)¹_σ` for every `σ < θ`: if a well-ordered set of type at least `ρ` is divided into
fewer than `θ` pieces then some piece has type at least `ρ`. -/
def Indec (θ : Cardinal.{u}) (ρ : Ordinal.{u}) : Prop :=
  ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V] (ι : Type u), #ι < θ → ρ ≤ typeLT V →
    ∀ f : V → ι, ∃ i, ρ ≤ typeLT {v : V | f v = i}

section
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] {κ T : Cardinal.{u}}

omit [WellFoundedLT W] in
/-- A maximal homogeneous subset of `X`. -/
lemma exists_max_hom (r : W → W → Prop) (X : Set W) :
    ∃ L ⊆ X, Hom r L ∧ ∀ b ∈ X, b ∉ L → ∃ d ∈ L, ¬ Adj r b d := by
  obtain ⟨L, hL⟩ := zorn_subset {L : Set W | L ⊆ X ∧ Hom r L} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ hab
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 a (h has) b hbt hab
    · exact (hc hs).2 a has b (h hbt) hab)
  refine ⟨L, hL.prop.1, hL.prop.2, fun b hb hbL => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : insert b L ∈ {L : Set W | L ⊆ X ∧ Hom r L} := by
    refine ⟨insert_subset hb hL.prop.1, ?_⟩
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact absurd hxy (lt_irrefl _)
    · exact (hcon y hy).1 hxy
    · exact (hcon x hx).2 hxy
    · exact hL.prop.2 x hx y hy hxy
  exact hbL (hL.le_of_ge h1 (subset_insert b L) (mem_insert b L))

/-- **Unbalanced Erdős–Rado theorem**: if there is no `r`-homogeneous set of size `κ`, there is
a set of full size homogeneous for `¬ r`. -/
lemma erdos_rado (hκ : κ.IsRegular) (hκT : κ ≤ T) (hpow : ∀ σ < κ, T ^ σ ≤ T)
    (hW : typeLT W = (succ T).ord) (r : W → W → Prop) (h : ∀ H : Set W, Hom r H → #H < κ) :
    ∃ Y : Set W, #Y = #W ∧ Hom (fun a b => ¬ r a b) Y := by
  obtain ⟨L, -, hLc⟩ := reflect hκ hκT hpow hW
    (fun a L => (∀ d ∈ L, r d a) ∧ ∀ b < a, r b a → b ∉ L → ∃ d ∈ L, ¬ Adj r b d) (by
      intro a
      obtain ⟨L, hL1, hL2, hL3⟩ := exists_max_hom r {b | b < a ∧ r b a}
      exact ⟨L, fun x hx => (hL1 hx).1, h L hL2, fun d hd => (hL1 hd).2,
        fun b hb hr => hL3 b ⟨hb, hr⟩⟩)
  refine ⟨_, hLc, ?_⟩
  rintro b ⟨hb1, hb2, -⟩ a ⟨ha1, ha2, ha3⟩ hba hr
  obtain ⟨d, hd, hnd⟩ := ha3 b hba hr (fun hbL => lt_irrefl b (hb1 hbL))
  exact hnd ⟨fun hbd => absurd (hb1 hd) (not_lt.2 hbd.le), fun _ => hb2 d hd⟩

/-- The same inside a subset of full size. -/
lemma erdos_rado_sub (hκ : κ.IsRegular) (hκT : κ ≤ T) (hpow : ∀ σ < κ, T ^ σ ≤ T)
    (hW : typeLT W = (succ T).ord) (r : W → W → Prop) {X : Set W} (hX : #X = #W)
    (h : ∀ H ⊆ X, Hom r H → #H < κ) :
    ∃ Y ⊆ X, #Y = #W ∧ Hom (fun a b => ¬ r a b) Y := by
  obtain ⟨Y, hY1, hY2⟩ := erdos_rado hκ hκT hpow (type_of_card hW hX)
    (fun a b : X => r a b) (by
      intro H hH
      have h1 := h (Subtype.val '' H) (by rintro _ ⟨x, _, rfl⟩; exact x.2) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact hH x hx y hy hxy)
      rwa [mk_image_eq Subtype.val_injective] at h1)
  refine ⟨Subtype.val '' Y, by rintro _ ⟨x, _, rfl⟩; exact x.2, ?_, ?_⟩
  · rw [mk_image_eq Subtype.val_injective, hY1, hX]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hY2 x hx y hy hxy

lemma ord_le_type {H : Set W} (h : κ ≤ #H) : κ.ord ≤ typeLT H := by
  rw [Cardinal.ord_le, card_type]; exact h

/-- Transfer of an `Arrow` hypothesis to a subset of full size. -/
lemma Arrow.on_subset {β γ : Ordinal.{u}} (hA : Arrow (succ T).ord β γ)
    (hW : typeLT W = (succ T).ord) (r : W → W → Prop) {X : Set W} (hX : #X = #W) :
    (∃ H ⊆ X, typeLT H = β ∧ Hom r H) ∨
    (∃ H ⊆ X, typeLT H = γ ∧ Hom (fun a b => ¬ r a b) H) := by
  have h1 : typeLT (succ T).ord.ToType ≤ typeLT X := by
    rw [type_toType, type_of_card hW hX]
  obtain ⟨f, hf⟩ := exists_strictMono_of_le h1
  have hg : StrictMono (fun x => (f x : W)) := fun a b hab => hf hab
  have key : ∀ H : Set (succ T).ord.ToType,
      typeLT ((fun x => (f x : W)) '' H) = typeLT H := by
    intro H
    have h2 : StrictMono (fun x : H => (f x.1 : W)) := fun a b hab => hf hab
    have h3 : (fun x => (f x : W)) '' H = Set.range (fun x : H => (f x.1 : W)) := by
      ext y; simp
    rw [h3, type_range _ h2]
  rcases hA (fun a b => r (f a) (f b)) with ⟨H, hH1, hH2⟩ | ⟨H, hH1, hH2⟩
  · refine Or.inl ⟨(fun x => (f x : W)) '' H, ?_, (key H).trans hH1, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact (f x).2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hH2 x hx y hy (hg.lt_iff_lt.1 hxy)
  · refine Or.inr ⟨(fun x => (f x : W)) '' H, ?_, (key H).trans hH1, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact (f x).2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hH2 x hx y hy (hg.lt_iff_lt.1 hxy)

/-- `X` is the union of a set without `r`-homogeneous subsets of type `ρ` and a set without
`¬ r`-homogeneous subsets of size `κ`. -/
def Small (κ : Cardinal.{u}) (ρ : Ordinal.{u}) (r : W → W → Prop) (X : Set W) : Prop :=
  ∃ P : Set W, (∀ H ⊆ X, H ⊆ P → Hom r H → ¬ ρ ≤ typeLT H) ∧
    (∀ H ⊆ X, Disjoint H P → Hom (fun a b => ¬ r a b) H → #H < κ)

lemma Small.mono {ρ : Ordinal.{u}} {r : W → W → Prop} {X Y : Set W} (h : Small κ ρ r Y)
    (hXY : X ⊆ Y) : Small κ ρ r X := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨P, fun H hH => h1 H (hH.trans hXY), fun H hH => h2 H (hH.trans hXY)⟩

lemma Indec.cover {θ : Cardinal.{u}} {ρ : Ordinal.{u}} (hρ : Indec θ ρ) {ι : Type u}
    (hι : #ι < θ) {H : Set W} (hH : ρ ≤ typeLT H) (X : ι → Set W) (hX : ∀ x ∈ H, ∃ i, x ∈ X i) :
    ∃ i, ρ ≤ typeLT ↥(H ∩ X i) := by
  choose f hf using fun x : H => hX x x.2
  obtain ⟨i, hi⟩ := hρ H ι hι hH f
  refine ⟨i, hi.trans ?_⟩
  exact le_type_of_strictMono (W := ↥(H ∩ X i))
    (fun v => ⟨v.1.1, v.1.2, by have := hf v.1; rwa [show f v.1 = i from v.2] at this⟩)
    (fun a b hab => hab)

lemma Small.iUnion {θ : Cardinal.{u}} {ρ : Ordinal.{u}} (hκ : κ.IsRegular) (hθκ : θ ≤ κ)
    (hρ : Indec θ ρ) {r : W → W → Prop} {ι : Type u} (hι : #ι < θ) {X : ι → Set W}
    (h : ∀ i, Small κ ρ r (X i)) : Small κ ρ r (⋃ i, X i) := by
  choose P h1 h2 using h
  refine ⟨⋃ i, X i ∩ P i, fun H hH hHP hr hty => ?_, fun H hH hHP hr => ?_⟩
  · obtain ⟨i, hi⟩ := hρ.cover hι hty (fun i => X i ∩ P i) (fun x hx => mem_iUnion.1 (hHP hx))
    exact h1 i (H ∩ (X i ∩ P i)) (fun x hx => hx.2.1) (fun x hx => hx.2.2)
      (hr.mono inter_subset_left) hi
  · have h3 : H ⊆ ⋃ i, H ∩ X i := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hH hx)
      exact mem_iUnion.2 ⟨i, hx, hi⟩
    refine (mk_le_mk_of_subset h3).trans_lt
      ((card_iUnion_lt_iff_forall_of_isRegular hκ (hι.trans_le hθκ)).2 fun i => ?_)
    refine h2 i _ inter_subset_right ?_ (hr.mono inter_subset_left)
    refine Set.disjoint_left.2 fun x hx hxP => ?_
    exact Set.disjoint_left.1 hHP hx.1 (mem_iUnion.2 ⟨i, hx.2, hxP⟩)

/-- First case: if some initial segment is not small there is no sequence of length `ν` of
successive red sets of type `μ` above it with all cross pairs blue. -/
lemma no_blocks {θ : Cardinal.{u}} {ρ μ ν : Ordinal.{u}} (hκ : κ.IsRegular)
    (hθ : ℵ₀ ≤ θ) (hθκ : θ ≤ κ) (hρ : Indec θ ρ) (hρ0 : ρ ≠ 0) (hν : ν.card < θ)
    (hμν : μ.card ^ ν.card < θ) (r : W → W → Prop)
    (hred : ∀ H : Set W, Hom r H → ¬ ρ + μ ≤ typeLT H)
    (hblue : ∀ H : Set W, Hom (fun a b => ¬ r a b) H → ¬ κ.ord + ν ≤ typeLT H)
    {a₀ : W} (ha₀ : ¬ Small κ ρ r (Iio a₀)) (K : ν.ToType → Set W)
    (hK1 : ∀ j, ∀ y ∈ K j, a₀ ≤ y) (hK2 : ∀ j, typeLT (K j) = μ) (hK3 : ∀ j, Hom r (K j))
    (hK4 : ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x < y ∧ ¬ r x y) : False := by
  classical
  let X : (ν.ToType ⊕ ((j : ν.ToType) → K j)) → Set W :=
    Sum.elim (fun j => {x | x < a₀ ∧ ∀ y ∈ K j, r x y}) (fun f => {x | x < a₀ ∧ ∀ j, ¬ r x (f j)})
  have hcov : Iio a₀ ⊆ ⋃ i, X i := by
    intro x hx
    by_cases h : ∃ j, ∀ y ∈ K j, r x y
    · obtain ⟨j, hj⟩ := h
      exact mem_iUnion.2 ⟨Sum.inl j, hx, hj⟩
    · push Not at h
      choose f hf1 hf2 using h
      exact mem_iUnion.2 ⟨Sum.inr fun j => ⟨f j, hf1 j⟩, hx, hf2⟩
  have hcard : #(ν.ToType ⊕ ((j : ν.ToType) → K j)) < θ := by
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    refine Cardinal.add_lt_of_lt hθ (by rwa [mk_toType]) ?_
    have h1 : (fun j => #(K j)) = fun _ => μ.card := funext fun j => by rw [← card_type, hK2]
    rw [mk_pi, h1]
    simpa [mk_toType] using hμν
  have h1 : ∃ i, ¬ Small κ ρ r (X i) := by
    by_contra hcon
    push Not at hcon
    exact ha₀ ((Small.iUnion hκ hθκ hρ hcard hcon).mono hcov)
  obtain ⟨i | f, hi⟩ := h1
  · apply hi
    refine ⟨Set.univ, fun H hH _ hr hty => ?_, fun H _ hd _ => ?_⟩
    · refine hred (H ∪ K i) ?_ (add_le_type_union ?_ hty (hK2 i).ge)
      · rintro a (ha | ha) b (hb | hb) hab
        · exact hr a ha b hb hab
        · exact (hH ha).2 b hb
        · exact absurd ((hH hb).1.trans_le (hK1 i a ha)) hab.not_gt
        · exact hK3 i a ha b hb hab
      · intro x hx y hy
        exact (hH hx).1.trans_le (hK1 i y hy)
    · have : H = ∅ := by simpa using hd
      subst this
      simpa using hκ.pos
  · apply hi
    refine ⟨∅, fun H hH hHe hr hty => ?_, fun H hH _ hr => ?_⟩
    · obtain rfl : H = ∅ := by simpa using hHe
      exact hρ0 (by simpa using hty)
    · by_contra hc
      have hfm : StrictMono (fun j => (f j : W)) := fun i j hij =>
        (hK4 i j hij (f i) (f i).2 (f j) (f j).2).1
      refine hblue (H ∪ Set.range fun j => (f j : W)) ?_
        (add_le_type_union ?_ (ord_le_type (not_lt.1 hc)) (by rw [type_range _ hfm, type_toType]))
      · rintro a (ha | ⟨i, rfl⟩) b (hb | ⟨j, rfl⟩) hab
        · exact hr a ha b hb hab
        · exact (hH ha).2 j
        · exact absurd ((hH hb).1.trans_le (hK1 i _ (f i).2)) hab.not_gt
        · exact (hK4 i j (hfm.lt_iff_lt.1 hab) (f i) (f i).2 (f j) (f j).2).2
      · rintro x hx _ ⟨j, rfl⟩
        exact (hH hx).1.trans_le (hK1 j _ (f j).2)

/-- First case, continued: below every `a` there is a set `L` of size less than `κ` such that no
red set of type `μ` in the blue neighbourhood of `a` above `a₀` can be put on top of `L`. -/
lemma exists_blocks {θ : Cardinal.{u}} {ρ μ ν : Ordinal.{u}} (hκ : κ.IsRegular)
    (hθ : ℵ₀ ≤ θ) (hθκ : θ ≤ κ) (hρ : Indec θ ρ) (hρ0 : ρ ≠ 0) (hμ0 : μ ≠ 0) (hμ : μ.card < θ)
    (hν : ν.card < θ) (hμν : μ.card ^ ν.card < θ) (r : W → W → Prop)
    (hred : ∀ H : Set W, Hom r H → ¬ ρ + μ ≤ typeLT H)
    (hblue : ∀ H : Set W, Hom (fun a b => ¬ r a b) H → ¬ κ.ord + ν ≤ typeLT H)
    {a₀ : W} (ha₀ : ¬ Small κ ρ r (Iio a₀)) (a : W) :
    ∃ L ⊆ Iio a, #L < κ ∧ (∀ d ∈ L, ¬ r d a) ∧
      ∀ K : Set W, (∀ b ∈ K, b < a ∧ a₀ ≤ b ∧ ¬ r b a) → typeLT K = μ → Hom r K →
        (∀ d ∈ L, ∀ x ∈ K, d < x ∧ ¬ r d x) → False := by
  classical
  let prec : Set W → Set W → Prop := fun K K' => ∀ x ∈ K, ∀ y ∈ K', x < y ∧ ¬ r x y
  let B : Set (Set W) := {K | (∀ b ∈ K, b < a ∧ a₀ ≤ b ∧ ¬ r b a) ∧ typeLT K = μ ∧ Hom r K}
  have hBne : ∀ K ∈ B, K.Nonempty := by
    intro K hK
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact hμ0 (by simpa using hK.2.1.symm)
  obtain ⟨S, hS⟩ := zorn_subset
    {S : Set (Set W) | S ⊆ B ∧ S.Pairwise fun K K' => prec K K' ∨ prec K' K} (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
        fun s hs => subset_sUnion_of_mem hs⟩
      rintro K ⟨s, hs, hK⟩ K' ⟨t, ht, hK'⟩ hne
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 (h hK) hK' hne
      · exact (hc hs).2 hK (h hK') hne)
  have hSB : S ⊆ B := hS.prop.1
  have hSP := hS.prop.2
  -- the least element of a block
  have hm : ∀ K : S, ∃ x ∈ (K : Set W), ∀ y ∈ (K : Set W), x ≤ y := by
    intro K
    have hne := hBne K (hSB K.2)
    exact ⟨_, (wellFounded_lt (α := W)).min_mem _ hne, fun y hy =>
      not_lt.1 ((wellFounded_lt (α := W)).not_lt_min _ hy)⟩
  choose m hm1 hm2 using hm
  have hmprec : ∀ K K' : S, m K < m K' → prec K K' := by
    intro K K' hlt
    have hne : (K : Set W) ≠ K' := by
      intro h
      have : K = K' := Subtype.ext h
      rw [this] at hlt
      exact lt_irrefl _ hlt
    rcases hSP K.2 K'.2 hne with h | h
    · exact h
    · exact absurd ((h _ (hm1 K') _ (hm1 K)).1) hlt.not_gt
  have hmInj : Function.Injective m := by
    intro K K' h
    by_contra hne
    have hne' : (K : Set W) ≠ K' := fun h => hne (Subtype.ext h)
    rcases hSP K.2 K'.2 hne' with h1 | h1
    · exact absurd ((h1 _ (hm1 K) _ (hm1 K')).1) (by rw [h]; exact lt_irrefl _)
    · exact absurd ((h1 _ (hm1 K') _ (hm1 K)).1) (by rw [h]; exact lt_irrefl _)
  have hMtype : typeLT (Set.range m) < ν := by
    by_contra hcon
    have h1 : typeLT ν.ToType ≤ typeLT (Set.range m) := by
      rw [type_toType]; exact not_lt.1 hcon
    obtain ⟨f, hf⟩ := exists_strictMono_of_le h1
    have h2 : ∀ j, ∃ K : S, m K = f j := fun j => (f j).2
    choose K hK using h2
    refine no_blocks hκ hθ hθκ hρ hρ0 hν hμν r hred hblue ha₀ (fun j => (K j : Set W))
      (fun j y hy => ((hSB (K j).2).1 y hy).2.1) (fun j => (hSB (K j).2).2.1)
      (fun j => (hSB (K j).2).2.2) (fun i j hij => hmprec (K i) (K j) ?_)
    rw [hK, hK]
    exact hf hij
  have hScard : #S < κ := by
    rw [← mk_range_eq m hmInj, ← card_type]
    exact ((Ordinal.card_le_card hMtype.le).trans_lt hν).trans_le hθκ
  refine ⟨⋃₀ S, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨K, hK, hx⟩
    exact ((hSB hK).1 x hx).1
  · rw [sUnion_eq_iUnion]
    refine (card_iUnion_lt_iff_forall_of_isRegular hκ hScard).2 fun K => ?_
    rw [← card_type, (hSB K.2).2.1]
    exact hμ.trans_le hθκ
  · rintro x ⟨K, hK, hx⟩
    exact ((hSB hK).1 x hx).2.2
  · intro K hK1 hK2 hK3 hK4
    have hKB : K ∈ B := ⟨hK1, hK2, hK3⟩
    have h1 : insert K S ∈
        {S : Set (Set W) | S ⊆ B ∧ S.Pairwise fun K K' => prec K K' ∨ prec K' K} := by
      refine ⟨insert_subset hKB hSB, ?_⟩
      rintro K₁ (rfl | h₁) K₂ (rfl | h₂) hne
      · exact absurd rfl hne
      · exact Or.inr fun x hx y hy => hK4 x ⟨K₂, h₂, hx⟩ y hy
      · exact Or.inl fun x hx y hy => hK4 x ⟨K₁, h₁, hx⟩ y hy
      · exact hSP h₁ h₂ hne
    have h2 : K ∈ S := hS.le_of_ge h1 (subset_insert K S) (mem_insert K S)
    obtain ⟨x, hx⟩ := hBne K hKB
    exact lt_irrefl x (hK4 x ⟨K, h2, hx⟩ x hx).1

/-- **Key step.** There are sets `T' ⊆ E` of full size such that for every `a ∈ T'` the blue
neighbourhood of `a` inside `E` contains no red set of type `ρ`. -/
lemma key {θ : Cardinal.{u}} {ρ μ ν : Ordinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) (hW : typeLT W = (succ T).ord)
    (hθ : ℵ₀ ≤ θ) (hθκ : θ ≤ κ) (hρ : Indec θ ρ) (hρ0 : ρ ≠ 0) (hμ0 : μ ≠ 0) (hμρ : μ ≤ ρ)
    (hμ : μ.card < θ) (hν : ν.card < θ) (hμν : μ.card ^ ν.card < θ) (r : W → W → Prop)
    (hred : ∀ H : Set W, Hom r H → ¬ ρ + μ ≤ typeLT H)
    (hblue : ∀ H : Set W, Hom (fun a b => ¬ r a b) H → ¬ κ.ord + ν ≤ typeLT H) :
    ∃ E T' : Set W, T' ⊆ E ∧ #T' = #W ∧
      ∀ a ∈ T', ∀ H ⊆ E, (∀ b ∈ H, b < a ∧ ¬ r b a) → Hom r H → ¬ ρ ≤ typeLT H := by
  classical
  have hT : ℵ₀ ≤ T := hκ.aleph0_le.trans hκT
  by_cases hsm : ∀ a₀ : W, Small κ ρ r (Iio a₀)
  · -- second case: every initial segment is small
    obtain ⟨L, -, hLc⟩ := reflect hκ hκT hpow hW
      (fun a L => (∀ d ∈ L, ¬ r d a) ∧ ∃ P : Set W,
        (∀ H ⊆ Iio a, H ⊆ P → Hom r H → ¬ ρ ≤ typeLT H) ∧
        ∀ b < a, ¬ r b a → b ∉ P → b ∉ L → ∃ d ∈ L, ¬ Adj (fun a b => ¬ r a b) b d) (by
        intro a
        obtain ⟨P, hP1, hP2⟩ := hsm a
        obtain ⟨L, hL1, hL2, hL3⟩ :=
          exists_max_hom (fun a b => ¬ r a b) {b | b < a ∧ ¬ r b a ∧ b ∉ P}
        refine ⟨L, fun x hx => (hL1 hx).1, hP2 L (fun x hx => (hL1 hx).1)
          (Set.disjoint_left.2 fun x hx => (hL1 hx).2.2) hL2, fun d hd => (hL1 hd).2.1, P, hP1,
          fun b hb hr hbP => hL3 b ⟨hb, hr, hbP⟩⟩)
    refine ⟨{b | L ⊆ Iio b ∧ ∀ d ∈ L, ¬ r d b}, _, ?_, hLc, ?_⟩
    · rintro a ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro a ⟨ha1, ha2, P, hP1, hP2⟩ H hHE hHa hHr
      refine hP1 H (fun b hb => (hHa b hb).1) (fun b hb => ?_) hHr
      by_contra hbP
      obtain ⟨d, hd, hnd⟩ := hP2 b (hHa b hb).1 (hHa b hb).2 hbP
        (fun hbL => lt_irrefl b ((hHE hb).1 hbL))
      exact hnd ⟨fun hbd => absurd ((hHE hb).1 hd) (not_lt.2 hbd.le), fun _ => (hHE hb).2 d hd⟩
  · push Not at hsm
    obtain ⟨a₀, ha₀⟩ := hsm
    obtain ⟨L, -, hLc⟩ := reflect hκ hκT hpow hW
      (fun a L => (∀ d ∈ L, ¬ r d a) ∧
        ∀ K : Set W, (∀ b ∈ K, b < a ∧ a₀ ≤ b ∧ ¬ r b a) → typeLT K = μ → Hom r K →
          (∀ d ∈ L, ∀ x ∈ K, d < x ∧ ¬ r d x) → False) (by
        intro a
        obtain ⟨L, h1, h2, h3, h4⟩ := exists_blocks hκ hθ hθκ hρ hρ0 hμ0 hμ hν hμν r hred hblue ha₀ a
        exact ⟨L, h1, h2, h3, h4⟩)
    refine ⟨{b | a₀ ≤ b ∧ L ⊆ Iio b ∧ ∀ d ∈ L, ¬ r d b},
      {a | L ⊆ Iio a ∧ (∀ d ∈ L, ¬ r d a) ∧
        ∀ K : Set W, (∀ b ∈ K, b < a ∧ a₀ ≤ b ∧ ¬ r b a) → typeLT K = μ → Hom r K →
          (∀ d ∈ L, ∀ x ∈ K, d < x ∧ ¬ r d x) → False} \ Iio a₀, ?_, ?_, ?_⟩
    · rintro a ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨not_lt.1 h3, h1, h2⟩
    · exact card_diff hT hW hLc (mk_Iio_le hW a₀)
    · rintro a ⟨⟨ha1, ha2, ha3⟩, -⟩ H hHE hHa hHr hty
      obtain ⟨K, hKH, hK⟩ := exists_subset_type (hμρ.trans hty)
      refine ha3 K (fun b hb => ⟨(hHa b (hKH hb)).1, (hHE (hKH hb)).1, (hHa b (hKH hb)).2⟩) hK
        (hHr.mono hKH) (fun d hd x hx => ⟨(hHE (hKH hx)).2.1 hd, (hHE (hKH hx)).2.2 d hd⟩)

/-- **The extension theorem.** -/
theorem extension {θ : Cardinal.{u}} {ρ μ ν : Ordinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) (hθ : ℵ₀ ≤ θ) (hθκ : θ ≤ κ) (hρ : Indec θ ρ)
    (hρT : ρ < (succ T).ord) (hμρ : μ ≤ ρ)
    (hμ : μ.card < θ) (hν : ν.card < θ) (hμν : μ.card ^ ν.card < θ)
    (hA : Arrow (succ T).ord ρ (κ.ord + ν)) : Arrow (succ T).ord (ρ + μ) (κ.ord + ν) := by
  classical
  have hT : ℵ₀ ≤ T := hκ.aleph0_le.trans hκT
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simpa using hA
  have hρ0 : ρ ≠ 0 := fun h => hμ0 (by rw [h] at hμρ; simpa using hμρ)
  intro r
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hW : typeLT (succ T).ord.ToType = (succ T).ord := type_toType _
  have hred : ∀ H : Set (succ T).ord.ToType, Hom r H → ¬ ρ + μ ≤ typeLT H := by
    intro H hH hty
    obtain ⟨H', hH', hty'⟩ := exists_subset_type hty
    obtain ⟨a, ha, b, hb, hab, hn⟩ := hc1 H' hty'
    exact hn (hH a (hH' ha) b (hH' hb) hab)
  have hblue : ∀ H : Set (succ T).ord.ToType, Hom (fun a b => ¬ r a b) H →
      ¬ κ.ord + ν ≤ typeLT H := by
    intro H hH hty
    obtain ⟨H', hH', hty'⟩ := exists_subset_type hty
    obtain ⟨a, ha, b, hb, hab, hn⟩ := hc2 H' hty'
    exact hH a (hH' ha) b (hH' hb) hab hn
  obtain ⟨E, T', hTE, hTc, hkey⟩ :=
    key hκ hκT hpow hW hθ hθκ hρ hρ0 hμ0 hμρ hμ hν hμν r hred hblue
  have hEc : #E = #(succ T).ord.ToType :=
    le_antisymm (mk_set_le E) (hTc ▸ mk_le_mk_of_subset hTE)
  -- a red set of type `ρ` inside `E`
  obtain ⟨H, hHE, hHt, hHr⟩ : ∃ H ⊆ E, typeLT H = ρ ∧ Hom r H := by
    rcases hA.on_subset hW r hEc with h | ⟨H, -, h2, h3⟩
    · exact h
    · exact absurd h2.ge (hblue H h3)
  have hHcard : #H ≤ T := by
    rw [← card_type, hHt]
    exact lt_succ_iff.1 (lt_ord.1 hρT)
  obtain ⟨s, hs⟩ := bounded hT hW H hHcard
  -- a red set of type `μ` inside `T'` above `H`
  obtain ⟨K, hKT, hKt, hKr⟩ : ∃ K ⊆ T' \ Iio s, typeLT K = μ ∧ Hom r K := by
    have hc : #(T' \ Iio s : Set _) = #(succ T).ord.ToType :=
      card_diff hT hW hTc (mk_Iio_le hW s)
    by_cases h : ∀ H ⊆ T' \ Iio s, Hom r H → #H < κ
    · obtain ⟨Y, -, hY1, hY2⟩ := erdos_rado_sub hκ hκT hpow hW r hc h
      refine absurd ?_ (hblue Y hY2)
      rw [type_of_card hW hY1]
      refine (Ordinal.isPrincipal_add_ord ?_ ?_ ?_).le
      · exact hT.trans (le_succ T)
      · exact ord_lt_ord.2 (lt_succ_iff.2 hκT)
      · exact lt_ord.2 (((hν.trans_le hθκ).trans_le hκT).trans (lt_succ T))
    · push Not at h
      obtain ⟨H', h1, h2, h3⟩ := h
      have h4 : μ ≤ typeLT H' := by
        refine le_trans ?_ (ord_le_type h3)
        exact (lt_ord.2 (hμ.trans_le hθκ)).le
      obtain ⟨K, hK1, hK2⟩ := exists_subset_type h4
      exact ⟨K, hK1.trans h1, hK2, h2.mono hK1⟩
  -- divide `H` into the points red to all of `K` and `|μ|` further pieces
  have hKcard : #(Option K) < θ := by
    rw [mk_option, ← card_type, hKt]
    exact Cardinal.add_lt_of_lt hθ hμ (one_lt_aleph0.trans_le hθ)
  obtain ⟨i, hi⟩ := hρ.cover hKcard (H := H) hHt.ge
    (fun i => i.elim {x | ∀ y ∈ K, r x y} (fun y => {x | ¬ r x y})) (by
      intro x _
      by_cases h : ∀ y ∈ K, r x y
      · exact ⟨none, h⟩
      · push Not at h
        obtain ⟨y, hy, hxy⟩ := h
        exact ⟨some ⟨y, hy⟩, hxy⟩)
  have hHK : ∀ x ∈ H, ∀ y ∈ K, x < y := fun x hx y hy =>
    (hs x hx).trans_le (not_lt.1 (hKT hy).2)
  rcases i with _ | y
  · refine hred ((H ∩ {x | ∀ y ∈ K, r x y}) ∪ K) ?_
      (add_le_type_union (fun x hx y hy => hHK x hx.1 y hy) hi hKt.ge)
    rintro a (ha | ha) b (hb | hb) hab
    · exact hHr a ha.1 b hb.1 hab
    · exact ha.2 b hb
    · exact absurd (hHK b hb.1 a ha) hab.not_gt
    · exact hKr a ha b hb hab
  · exact hkey y (hKT y.2).1 (H ∩ {x | ¬ r x y}) (inter_subset_left.trans hHE)
      (fun b hb => ⟨hHK b hb.1 y y.2, hb.2⟩) (hHr.mono inter_subset_left) hi

end

end T1172
