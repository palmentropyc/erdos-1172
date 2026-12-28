import T1172.Words
import T1172.Parts

/-!
`2 ^ τ = τ⁺ = κ` implies `κ⁺ ↛ [κ² + τ²]²_τ`. The case `τ = ℵ₀` with two colours is DotCSV's theorem
(December 2026, Problem 1170), which answers part (5) of Problem 1172. The method is DotCSV's.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

section
variable {τ : Cardinal.{u}}

lemma mk_of_type' {I : Type u} [LinearOrder I] [WellFoundedLT I] (hI : typeLT I = τ.ord) :
    #I = τ := by
  have := congrArg Ordinal.card hI
  simpa using this

lemma mk_Iio_lt' {I : Type u} [LinearOrder I] [WellFoundedLT I] (hI : typeLT I = τ.ord) (i : I) :
    #(Iio i) < τ := by
  have h := type_Iio_lt i
  rw [hI, lt_ord] at h
  exact h

/-- Test functions: at most `τ` many injective sequences of length `τ` can be coloured with
`τ` colours so that each of them receives all colours. -/
lemma exists_tester {Ω Γ I : Type u} [LinearOrder I] [WellFoundedLT I] (hτ : ℵ₀ ≤ τ)
    (hI : typeLT I = τ.ord) [Nonempty Γ] (hΓ : #Γ ≤ τ) (R : Set (I → Ω)) (hR : #R ≤ τ)
    (hinj : ∀ B ∈ R, Function.Injective B) :
    ∃ g : Ω → Γ, ∀ B ∈ R, ∀ γ, ∃ i, g (B i) = γ := by
  classical
  rcases Set.eq_empty_or_nonempty R with rfl | ⟨B₀, hB₀⟩
  · exact ⟨fun _ => Classical.arbitrary Γ, fun B hB => absurd hB (by simp)⟩
  have hIne : Nonempty I := by
    rw [← mk_ne_zero_iff, mk_of_type' hI]
    exact (aleph0_pos.trans_le hτ).ne'
  have hΩ : Nonempty Ω := ⟨B₀ (Classical.arbitrary I)⟩
  obtain ⟨e⟩ : Nonempty ((R × Γ) ↪ I) := by
    rw [← Cardinal.le_def, mk_of_type' hI, mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hR hΓ).trans (mul_eq_self hτ).le
  have hstep : ∀ (i : I) (ih : ∀ j, j < i → Ω), ∃ y : Ω, ∀ q : R × Γ, e q = i →
      y ∈ Set.range q.1.1 ∧ ∀ j, ∀ hj : j < i, ih j hj ≠ y := by
    intro i ih
    by_cases hq : ∃ q, e q = i
    · obtain ⟨q, hq⟩ := hq
      obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ Set.range q.1.1, y ∉ Set.range fun j : Iio i => ih j.1 j.2 := by
        by_contra hcon
        push Not at hcon
        have h1 : #(Set.range q.1.1) ≤ #(Iio i) :=
          (mk_le_mk_of_subset hcon).trans mk_range_le
        rw [mk_range_eq _ (hinj _ q.1.2), mk_of_type' hI] at h1
        exact absurd (mk_Iio_lt' hI i) h1.not_gt
      refine ⟨y, fun q' hq' => ?_⟩
      have h2 : q' = q := e.injective (hq'.trans hq.symm)
      subst h2
      exact ⟨hy1, fun j hj h => hy2 ⟨⟨j, hj⟩, h⟩⟩
    · exact ⟨Classical.arbitrary Ω, fun q h => absurd ⟨q, h⟩ hq⟩
  choose F hF using hstep
  let w : I → Ω := (wellFounded_lt (α := I)).fix F
  have hw : ∀ i, w i = F i (fun j _ => w j) := fun i => (wellFounded_lt (α := I)).fix_eq F i
  have hw1 : ∀ q : R × Γ, w (e q) ∈ Set.range q.1.1 := by
    intro q
    rw [hw]
    exact (hF _ _ q rfl).1
  have hw2 : ∀ q : R × Γ, ∀ j < e q, w j ≠ w (e q) := by
    intro q j hj
    rw [hw (e q)]
    exact (hF _ (fun j _ => w j) q rfl).2 j hj
  have hw3 : ∀ q q' : R × Γ, w (e q) = w (e q') → q = q' := by
    intro q q' h
    rcases lt_trichotomy (e q) (e q') with h1 | h1 | h1
    · exact absurd h (hw2 q' _ h1)
    · exact e.injective h1
    · exact absurd h.symm (hw2 q _ h1)
  refine ⟨fun y => if h : ∃ q, w (e q) = y then h.choose.2 else Classical.arbitrary Γ, ?_⟩
  intro B hB γ
  obtain ⟨i, hi⟩ := hw1 (⟨B, hB⟩, γ)
  refine ⟨i, ?_⟩
  have h1 : ∃ q, w (e q) = B i := ⟨_, hi.symm⟩
  beta_reduce
  rw [dite_eq_left h1]
  have h2 := h1.choose_spec
  have h3 := hw3 _ _ (h2.trans hi)
  rw [h3]

lemma card_finset_le {α : Type u} (hτ : ℵ₀ ≤ τ) (h : #α ≤ τ) : #(Finset α) ≤ τ := by
  rcases finite_or_infinite α with hf | hf
  · have := Fintype.ofFinite α
    rw [mk_finset_of_fintype]
    refine le_trans ?_ hτ
    exact (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) (natCast_lt_aleph0)).le
  · rw [mk_finset_of_infinite]; exact h

variable {W K I : Type u} [LinearOrder W] [WellFoundedLT W] [LinearOrder K] [WellFoundedLT K]
  [LinearOrder I] [WellFoundedLT I]

lemma exists_code (hτ : ℵ₀ ≤ τ) (hCH : 2 ^ τ = succ τ) (hK : typeLT K = (succ τ).ord)
    (hI : typeLT I = τ.ord) :
    ∃ code : (I → Finset (K × K)) → K, Function.Injective code := by
  have h1 : #(I → Finset (K × K)) ≤ #K := by
    have hsτ : ℵ₀ ≤ succ τ := hτ.trans (le_succ τ)
    have h2 : #(Finset (K × K)) ≤ succ τ := by
      refine card_finset_le hsτ ?_
      rw [mk_prod, Cardinal.lift_id, mk_of_type hK, mul_eq_self hsτ]
    rw [← Cardinal.power_def, mk_of_type' hI, mk_of_type hK]
    calc #(Finset (K × K)) ^ τ ≤ (succ τ) ^ τ := Cardinal.power_le_power_right h2
      _ = (2 ^ τ) ^ τ := by rw [hCH]
      _ = succ τ := by rw [← power_mul, mul_eq_self hτ, hCH]
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.1 h1
  exact ⟨f, f.injective⟩

/-- The threshold functions. -/
lemma exists_thresholds [DecidableEq K] (hτ : ℵ₀ ≤ τ) (hCH : 2 ^ τ = succ τ)
    (hK : typeLT K = (succ τ).ord) (hI : typeLT I = τ.ord) (hW : ∀ t : W, #(Iio t) ≤ succ τ)
    (code : (I → Finset (K × K)) → K) :
    ∃ h : W → K → K, (∀ s t, s < t → ∃ b, ∀ y, b ≤ y → h s y < h t y) ∧
      ∀ t, ∀ s : I → W, (∀ i, s i < t) → ∀ L : I → Finset (K × K), ∃ b, ∀ y, b ≤ y →
        ∀ F : Finset K, (∀ v ∈ F, v ≤ y) →
          code (fun i => L i ∪ F.image fun v => (v, h (s i) v)) < h t y := by
  classical
  have hsτ : ℵ₀ ≤ succ τ := hτ.trans (le_succ τ)
  have hstep : ∀ (t : W) (ih : ∀ s, s < t → K → K), ∃ G : K → K,
      (∀ s, ∀ hs : s < t, ∃ b, ∀ y, b ≤ y → ih s hs y < G y) ∧
      ∀ s : I → W, ∀ hs : (∀ i, s i < t), ∀ L : I → Finset (K × K), ∃ b, ∀ y, b ≤ y →
        ∀ F : Finset K, (∀ v ∈ F, v ≤ y) →
          code (fun i => L i ∪ F.image fun v => (v, ih (s i) (hs i) v)) < G y := by
    intro t ih
    let Q := Iio t ⊕ ((I → Iio t) × (I → Finset (K × K)))
    have hQ : #Q ≤ #K := by
      have h1 : #(I → Iio t) ≤ succ τ := by
        rw [← Cardinal.power_def, mk_of_type' hI]
        calc #(Iio t) ^ τ ≤ (succ τ) ^ τ := Cardinal.power_le_power_right (hW t)
          _ = (2 ^ τ) ^ τ := by rw [hCH]
          _ = succ τ := by rw [← power_mul, mul_eq_self hτ, hCH]
      have h2 : #(I → Finset (K × K)) ≤ succ τ := by
        obtain ⟨f, hf⟩ := exists_code (K := K) hτ hCH hK hI
        rw [← mk_of_type hK]
        exact mk_le_of_injective hf
      rw [mk_of_type hK, mk_sum, mk_prod]
      simp only [Cardinal.lift_id]
      exact Cardinal.add_le_of_le hsτ (hW t) ((mul_le_mul' h1 h2).trans (mul_eq_self hsτ).le)
    obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hQ
    -- the values to be exceeded at `y`
    let V : K → Set K := fun y => ⋃ q : {q : Q | e q ≤ y}, ⋃ F : {F : Finset K | ∀ v ∈ F, v ≤ y},
      {Sum.elim (fun s : Iio t => ih s.1 s.2 y) (fun z : (I → Iio t) × (I → Finset (K × K)) =>
        code (fun i => z.2 i ∪ F.1.image fun v => (v, ih (z.1 i).1 (z.1 i).2 v))) q.1}
    have hV : ∀ y, #(V y) ≤ τ := by
      intro y
      refine card_iUnion_le hτ ?_ fun q => card_iUnion_le hτ ?_ fun F => ?_
      · refine (mk_le_of_injective (f := fun q : {q : Q | e q ≤ y} => (⟨e q.1, q.2⟩ : Iic y)) ?_).trans
          (mk_Iic_le hτ hK y)
        intro q q' h
        exact Subtype.ext (e.injective (Subtype.ext_iff.1 h))
      · refine (mk_le_of_injective (f := fun F : {F : Finset K | ∀ v ∈ F, v ≤ y} =>
          (F.1.subtype (· ∈ Iic y) : Finset (Iic y))) ?_).trans
          (card_finset_le hτ (mk_Iic_le hτ hK y))
        intro F F' h
        apply Subtype.ext
        ext v
        have h1 : ∀ hv : v ≤ y, (⟨v, hv⟩ : Iic y) ∈ F.1.subtype (· ∈ Iic y) ↔
            (⟨v, hv⟩ : Iic y) ∈ F'.1.subtype (· ∈ Iic y) := fun hv => by
          have h2 : F.1.subtype (· ∈ Iic y) = F'.1.subtype (· ∈ Iic y) := h
          rw [h2]
        constructor
        · intro hv
          simpa using (h1 (F.2 v hv)).1 (by simpa using hv)
        · intro hv
          simpa using (h1 (F'.2 v hv)).2 (by simpa using hv)
      · simpa using one_le_aleph0.trans hτ
    choose G hG using fun y => bounded hτ hK (V y) (hV y)
    refine ⟨G, fun s hs => ⟨e (Sum.inl ⟨s, hs⟩), fun y hy => ?_⟩, fun s hs L =>
      ⟨e (Sum.inr (fun i => ⟨s i, hs i⟩, L)), fun y hy F hF => ?_⟩⟩
    · exact hG y _ (mem_iUnion.2 ⟨⟨_, hy⟩, mem_iUnion.2 ⟨⟨∅, by simp⟩, rfl⟩⟩)
    · exact hG y _ (mem_iUnion.2 ⟨⟨_, hy⟩, mem_iUnion.2 ⟨⟨F, hF⟩, rfl⟩⟩)
  choose Φ hΦ1 hΦ2 using hstep
  let h : W → K → K := (wellFounded_lt (α := W)).fix Φ
  have hh : ∀ t, h t = Φ t (fun s _ => h s) := fun t => (wellFounded_lt (α := W)).fix_eq Φ t
  refine ⟨h, fun s t hst => ?_, fun t s hs L => ?_⟩
  · obtain ⟨b, hb⟩ := hΦ1 t (fun s _ => h s) s hst
    refine ⟨b, fun y hy => ?_⟩
    rw [hh t]
    exact hb y hy
  · obtain ⟨b, hb⟩ := hΦ2 t (fun s _ => h s) s hs L
    refine ⟨b, fun y hy F hF => ?_⟩
    rw [hh t]
    exact hb y hy F hF

/-- **Theorem C.** If `2 ^ τ = τ⁺ = κ` there is a colouring of the pairs of `κ⁺` with `τ`
colours such that, whenever `H < T` have types `κ²` and `τ²`, a single point of `H` sees all
colours on `T`. -/
theorem theoremC (hτ : ℵ₀ ≤ τ) (hCH : 2 ^ τ = succ τ) (hW : typeLT W = (succ (succ τ)).ord)
    {Γ : Type u} [Nonempty Γ] (hΓ : #Γ ≤ τ) :
    ∃ c : W → W → Γ, ∀ H T : Set W, (∀ a ∈ H, ∀ t ∈ T, a < t) →
      (succ τ).ord * (succ τ).ord ≤ typeLT H → τ.ord * τ.ord ≤ typeLT T →
      ∃ a ∈ H, ∀ γ, ∃ t ∈ T, c a t = γ := by
  classical
  let K := (succ τ).ord.ToType
  let I := τ.ord.ToType
  have hK : typeLT K = (succ τ).ord := type_toType _
  have hI : typeLT I = τ.ord := type_toType _
  have hIic : ∀ y : K, #(Iic y) ≤ τ := fun y => mk_Iic_le hτ hK y
  have hWs : ∀ t : W, #(Iio t) ≤ succ τ := fun t => mk_Iio_le hW t
  have hKne : Nonempty K := by
    rw [← mk_ne_zero_iff, mk_of_type hK]
    exact (succ_pos τ).ne'
  have hIne : Nonempty I := by
    rw [← mk_ne_zero_iff, mk_of_type' hI]
    exact (aleph0_pos.trans_le hτ).ne'
  obtain ⟨u, d, x, hw⟩ := exists_walk (W := W) (K := K) (by rw [mk_of_type hK]; exact hWs)
  obtain ⟨code, hcode⟩ := exists_code (K := K) (I := I) hτ hCH hK hI
  obtain ⟨h, hh1, hh2⟩ := exists_thresholds (W := W) hτ hCH hK hI hWs code
  have htest : ∀ m : K, ∃ g : Finset (K × K) → Γ, ∀ B : I → Finset (K × K),
      Function.Injective B → code B ≤ m → ∀ γ, ∃ i, g (B i) = γ := by
    intro m
    obtain ⟨g, hg⟩ := exists_tester (Γ := Γ) hτ hI hΓ
      {B : I → Finset (K × K) | Function.Injective B ∧ code B ≤ m} (by
        refine (mk_le_of_injective (f := fun B : {B : I → Finset (K × K) |
          Function.Injective B ∧ code B ≤ m} => (⟨code B.1, B.2.2⟩ : Iic m)) ?_).trans (hIic m)
        intro B B' h
        exact Subtype.ext (hcode (Subtype.ext_iff.1 h))) (fun B hB => hB.1)
    exact ⟨g, fun B h1 h2 => hg B ⟨h1, h2⟩⟩
  choose g hg using htest
  have hmax : ∀ l : List K, ∃ m, l ≠ [] → m ∈ l ∧ ∀ v ∈ l, v ≤ m := by
    intro l
    induction l with
    | nil => exact ⟨Classical.arbitrary K, fun h => absurd rfl h⟩
    | cons v l ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases hl : l = []
      · exact ⟨v, fun _ => ⟨by simp, by simp [hl]⟩⟩
      · obtain ⟨h1, h2⟩ := hm hl
        rcases le_total v m with h3 | h3
        · refine ⟨m, fun _ => ⟨by simp [h1], ?_⟩⟩
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact h3
          · exact h2 z hz
        · refine ⟨v, fun _ => ⟨by simp, ?_⟩⟩
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact le_rfl
          · exact (h2 z hz).trans h3
  choose mx hmx using hmax
  refine ⟨fun a t => g (mx (x t a)) (((x t a).toFinset.filter fun v => h t v ≤ mx (x t a)).image
    fun v => (v, h t v)), ?_⟩
  intro H T hHT hH hT
  -- the columns
  have hprod : typeLT (I ×ₗ I) = τ.ord * τ.ord := by
    have h := type_prod_lex (α := I) (β := I) (· < ·) (· < ·)
    rw [hI] at h
    exact h
  rw [← hprod] at hT
  obtain ⟨tt, htt⟩ := exists_strictMono_of_le hT
  let col : I → I → W := fun n i => tt (toLex (n, i))
  have hcolT : ∀ n i, col n i ∈ T := fun n i => (tt (toLex (n, i))).2
  have hcol1 : ∀ n n' i i', n < n' → col n i < col n' i' := fun n n' i i' hn =>
    htt (Prod.Lex.toLex_lt_toLex.2 (Or.inl hn))
  have hcol2 : ∀ n i i', i < i' → col n i < col n i' := fun n i i' hi =>
    htt (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hi⟩))
  let J := I × I
  have hJ : #J ≤ τ := by
    rw [mk_prod, Cardinal.lift_id, mk_of_type' hI, mul_eq_self hτ]
  let col' : J → W := fun q => col q.1 q.2
  have hnx : ∀ n : I, ∃ n', n < n' := by
    intro n
    by_contra hcon
    push Not at hcon
    have h1 : (Set.univ : Set I) ⊆ insert n (Iio n) := fun i _ => by
      rcases lt_or_eq_of_le (hcon i) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have h2 := (mk_le_mk_of_subset h1).trans mk_insert_le
    rw [mk_univ, mk_of_type' hI] at h2
    exact absurd h2 (not_le.2 (Cardinal.add_lt_of_lt hτ (mk_Iio_lt' hI n)
      (one_lt_aleph0.trans_le hτ)))
  choose nx hnx using hnx
  let i₀ : I := Classical.arbitrary I
  -- synchronise
  obtain ⟨A, hAH, hA, p, r, hpr⟩ := hw.sync hτ hIic (not_sm_square hτ hH)
    (T := Set.range col') (mk_range_le.trans hJ) ⟨_, ⟨(i₀, i₀), rfl⟩⟩
    (by rintro a ha _ ⟨q, rfl⟩; exact hHT a ha _ (hcolT _ _))
  have hpr' : ∀ a ∈ A, ∀ n i, x (col n i) a = p a ++ r (col n i) := fun a ha n i =>
    hpr a ha _ ⟨(n, i), rfl⟩
  let L : I → I → Finset (K × K) := fun n i =>
    (r (col n i)).toFinset.image fun v => (v, h (col n i) v)
  have hbn : ∀ n, ∃ b, ∀ y, b ≤ y → ∀ F : Finset K, (∀ v ∈ F, v ≤ y) →
      code (fun i => L n i ∪ F.image fun v => (v, h (col n i) v)) < h (col (nx n) i₀) y :=
    fun n => hh2 (col (nx n) i₀) (col n) (fun i => hcol1 _ _ _ _ (hnx n)) (L n)
  choose bn hbn using hbn
  have hbs : ∀ q : J × J, ∃ b, col' q.1 < col' q.2 → ∀ y, b ≤ y →
      h (col' q.1) y < h (col' q.2) y := by
    intro q
    by_cases hq : col' q.1 < col' q.2
    · obtain ⟨b, hb⟩ := hh1 _ _ hq
      exact ⟨b, fun _ => hb⟩
    · exact ⟨Classical.arbitrary K, fun h => absurd h hq⟩
  choose bs hbs using hbs
  obtain ⟨η, hη⟩ := bounded hτ hK
    ((⋃ q : J, {v | v ∈ r (col' q)}) ∪ (Set.range bn ∪ Set.range bs)) (by
      refine (mk_union_le _ _).trans (Cardinal.add_le_of_le hτ (card_iUnion_le hτ hJ fun q => ?_)
        ((mk_union_le _ _).trans (Cardinal.add_le_of_le hτ (mk_range_le.trans ?_)
          (mk_range_le.trans ?_))))
      · have hfin : {v | v ∈ r (col' q)}.Finite := List.finite_toSet _
        exact (hfin.lt_aleph0).le.trans hτ
      · rw [mk_of_type' hI]
      · rw [mk_prod, Cardinal.lift_id]
        exact (mul_le_mul' hJ hJ).trans (mul_eq_self hτ).le)
  have hη1 : ∀ n i, ∀ v ∈ r (col n i), v < η := fun n i v hv =>
    hη v (Or.inl (mem_iUnion.2 ⟨(n, i), hv⟩))
  have hη2 : ∀ n, bn n < η := fun n => hη _ (Or.inr (Or.inl ⟨n, rfl⟩))
  have hη3 : ∀ q q' : J, col' q < col' q' → ∀ y, η ≤ y → h (col' q) y < h (col' q') y :=
    fun q q' hq y hy => hbs (q, q') hq y ((hη _ (Or.inr (Or.inr ⟨(q, q'), rfl⟩))).le.trans hy)
  -- the letter
  obtain ⟨ξ, hξ1, hξ2⟩ := hw.frequent hτ hIic η (col i₀ i₀) A
    (fun a ha => hHT a (hAH ha) _ (hcolT _ _)) hA
  obtain ⟨β, hβ⟩ := bounded hτ hK (⋃ q : J, ⋃ v : Iic ξ, {h (col' q) v.1})
    (card_iUnion_le hτ hJ fun q => card_iUnion_le hτ (hIic ξ) fun v => by
      simpa using one_le_aleph0.trans hτ)
  have hβ' : ∀ n i, ∀ v ≤ ξ, h (col n i) v < β := fun n i v hv =>
    hβ _ (mem_iUnion.2 ⟨(n, i), mem_iUnion.2 ⟨⟨v, hv⟩, rfl⟩⟩)
  -- the row
  obtain ⟨a, haA, haξ, z, hz, hzβ⟩ : ∃ a ∈ A, ξ ∈ x (col i₀ i₀) a ∧
      ∃ z ∈ x (col i₀ i₀) a, β < z := by
    by_contra hcon
    push Not at hcon
    refine hξ2 ((mk_le_mk_of_subset ?_).trans (hw.few hτ hIic β (col i₀ i₀)))
    rintro a ⟨ha1, ha2⟩
    exact ⟨hHT a (hAH ha1) _ (hcolT _ _), hcon a ha1 ha2⟩
  refine ⟨a, hAH haA, ?_⟩
  have hξp : ξ ∈ p a := by
    rw [hpr' a haA] at haξ
    rcases List.mem_append.1 haξ with h1 | h1
    · exact h1
    · exact absurd (hη1 _ _ _ h1) hξ1.not_gt
  obtain ⟨hm1, hm2⟩ := hmx (p a) (List.ne_nil_of_mem hξp)
  set m := mx (p a) with hm
  have hξm : ξ ≤ m := hm2 ξ hξp
  have hβm : β < m := by
    rw [hpr' a haA] at hz
    rcases List.mem_append.1 hz with h1 | h1
    · exact hzβ.trans_le (hm2 z h1)
    · exact (hzβ.trans (hη1 _ _ _ h1)).trans_le (hξ1.trans hξm)
  have hmxt : ∀ n i, mx (x (col n i) a) = m := by
    intro n i
    have h1 : m ∈ x (col n i) a := by
      rw [hpr' a haA]; exact List.mem_append_left _ hm1
    obtain ⟨h2, h3⟩ := hmx _ (List.ne_nil_of_mem h1)
    refine le_antisymm ?_ (h3 m h1)
    rw [hpr' a haA] at h2
    rcases List.mem_append.1 h2 with h4 | h4
    · rw [hpr' a haA]; exact hm2 _ h4
    · rw [hpr' a haA]; exact ((hη1 _ _ _ h4).trans_le (hξ1.trans hξm)).le
  -- the active letters of the prefix
  let F : J → Finset K := fun q => (p a).toFinset.filter fun v => h (col' q) v ≤ m
  have hFanti : ∀ q q', col' q < col' q' → F q' ⊆ F q := by
    intro q q' hq v hv
    simp only [F, Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rcases le_total v ξ with h1 | h1
    · exact ((hβ' q.1 q.2 v h1).trans hβm).le
    · exact (hη3 q q' hq v (hξ1.trans h1)).le.trans hv.2
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, ∀ q, (F q₁).card ≤ (F q).card := by
    have hne : (Set.range fun q => (F q).card).Nonempty := ⟨_, ⟨(i₀, i₀), rfl⟩⟩
    obtain ⟨q₁, h1⟩ := (wellFounded_lt (α := ℕ)).min_mem _ hne
    refine ⟨q₁, fun q => ?_⟩
    beta_reduce at h1
    rw [h1]
    exact not_lt.1 ((wellFounded_lt (α := ℕ)).not_lt_min _
      (show (F q).card ∈ Set.range fun q => (F q).card from ⟨q, rfl⟩))
  have hFeq : ∀ q, col' q₁ < col' q → F q = F q₁ := fun q hq =>
    Finset.eq_of_subset_of_card_le (hFanti _ _ hq) (hq₁ q)
  let n := nx q₁.1
  have hF1 : ∀ i, F (n, i) = F q₁ := fun i => hFeq (n, i) (hcol1 _ _ _ _ (hnx q₁.1))
  have hF2 : F (nx n, i₀) = F q₁ :=
    hFeq (nx n, i₀) (hcol1 _ _ _ _ ((hnx q₁.1).trans (hnx n)))
  have hξF : ξ ∈ F q₁ := by
    simp only [F, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hξp, ((hβ' _ _ ξ le_rfl).trans hβm).le⟩
  let B : I → Finset (K × K) := fun i => L n i ∪ (F q₁).image fun v => (v, h (col n i) v)
  have hBinj : Function.Injective B := by
    have h1 : ∀ i j, i < j → B i ≠ B j := by
      intro i j hij hB
      have h2 : (ξ, h (col n i) ξ) ∈ B j := by
        rw [← hB]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ξ, hξF, rfl⟩)
      have h3 : h (col n j) ξ = h (col n i) ξ := by
        rcases Finset.mem_union.1 h2 with h4 | h4
        · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h4
          obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
          rw [← hv2, hv1]
        · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h4
          obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
          rw [← hv2, hv1]
      exact absurd h3 (hη3 (n, i) (n, j) (hcol2 n i j hij) ξ hξ1).ne'
    intro i j hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact absurd hij (h1 i j h2)
    · exact h2
    · exact absurd hij.symm (h1 j i h2)
  -- the largest active letter
  obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ F q₁, ∀ v ∈ F q₁, v ≤ y := by
    obtain ⟨h1, h2⟩ := hmx (F q₁).toList (by
      intro h
      rw [Finset.toList_eq_nil] at h
      rw [h] at hξF
      exact absurd hξF (Finset.notMem_empty _))
    exact ⟨_, Finset.mem_toList.1 h1, fun v hv => h2 v (Finset.mem_toList.2 hv)⟩
  have hcodeB : code B ≤ m := by
    have h1 := hbn n y ((hη2 n).le.trans (hξ1.trans (hy2 ξ hξF))) (F q₁) hy2
    refine h1.le.trans ?_
    rw [← hF2] at hy1
    exact (Finset.mem_filter.1 hy1).2
  intro γ
  obtain ⟨i, hi⟩ := hg m B hBinj hcodeB γ
  refine ⟨col n i, hcolT n i, ?_⟩
  beta_reduce
  rw [hmxt, ← hi]
  congr 1
  rw [hpr' a haA, List.toFinset_append, Finset.filter_union, Finset.image_union, Finset.union_comm]
  have h1 : (r (col n i)).toFinset.filter (fun v => h (col n i) v ≤ m) = (r (col n i)).toFinset := by
    refine Finset.filter_true_of_mem fun v hv => ?_
    have h2 := hη1 n i v (List.mem_toFinset.1 hv)
    exact ((hβ' n i v (h2.le.trans hξ1)).trans hβm).le
  have h2 : (p a).toFinset.filter (fun v => h (col n i) v ≤ m) = F q₁ := hF1 i
  rw [h1, h2]

/-- A set of type `α + β` splits. -/
lemma split_type {X : Set W} {α β : Ordinal.{u}} (hX : α + β ≤ typeLT X) :
    ∃ H T : Set W, H ⊆ X ∧ T ⊆ X ∧ (∀ a ∈ H, ∀ t ∈ T, a < t) ∧ α ≤ typeLT H ∧ β ≤ typeLT T := by
  have h1 := type_sum_lex (α := α.ToType) (β := β.ToType) (· < ·) (· < ·)
  rw [type_toType, type_toType] at h1
  rw [← h1] at hX
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 hX
  refine ⟨Set.range fun a => (f (Sum.inl a) : W), Set.range fun b => (f (Sum.inr b) : W),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact Subtype.property _
  · rintro _ ⟨a, rfl⟩; exact Subtype.property _
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact f.map_rel_iff.2 (Sum.Lex.sep a b)
  · have h2 : StrictMono fun a => (f (Sum.inl a) : W) := fun a b hab =>
      f.map_rel_iff.2 (Sum.Lex.inl hab)
    rw [type_range _ h2, type_toType]
  · have h2 : StrictMono fun b => (f (Sum.inr b) : W) := fun a b hab =>
      f.map_rel_iff.2 (Sum.Lex.inr hab)
    rw [type_range _ h2, type_toType]

end

/-- `2 ^ τ = τ⁺` implies `τ⁺⁺ ↛ (κ² + τ²)²` for `κ = τ⁺`. -/
theorem not_arrow_square {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hCH : 2 ^ τ = succ τ) :
    ¬ Arrow (succ (succ τ)).ord ((succ τ).ord * (succ τ).ord + τ.ord * τ.ord)
      ((succ τ).ord * (succ τ).ord + τ.ord * τ.ord) := by
  intro hA
  obtain ⟨c, hc⟩ := theoremC (W := (succ (succ τ)).ord.ToType) hτ hCH (type_toType _)
    (Γ := ULift.{u} Bool) ((lt_aleph0_of_finite _).le.trans hτ)
  rcases hA (fun a b => c a b = ⟨true⟩) with ⟨X, hX1, hX2⟩ | ⟨X, hX1, hX2⟩
  · obtain ⟨H, T, hH, hT, hHT, h1, h2⟩ := split_type hX1.ge
    obtain ⟨a, ha, h3⟩ := hc H T hHT h1 h2
    obtain ⟨t, ht, h4⟩ := h3 ⟨false⟩
    have h5 := hX2 a (hH ha) t (hT ht) (hHT a ha t ht)
    rw [h4] at h5
    simp at h5
  · obtain ⟨H, T, hH, hT, hHT, h1, h2⟩ := split_type hX1.ge
    obtain ⟨a, ha, h3⟩ := hc H T hHT h1 h2
    obtain ⟨t, ht, h4⟩ := h3 ⟨true⟩
    exact hX2 a (hH ha) t (hT ht) (hHT a ha t ht) h4

/-- **Part 5** of Problem 1172: under CH, `ω₂ ↛ (ω₁² + ω²)²`. In particular "`ω₂ → (ξ)²₂` for all
`ξ < ω₂`" contradicts GCH. -/
theorem part5 (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1) :
    ¬ Arrow (ω_ (2 : Ordinal.{u})) (ω_ 1 * ω_ 1 + ω * ω) (ω_ 1 * ω_ 1 + ω * ω) := by
  have h1 : succ ℵ₀ = ℵ_ (1 : Ordinal.{u}) := succ_aleph0
  have h := not_arrow_square (τ := ℵ₀) le_rfl (by rw [h0, h1])
  rwa [h1, succ_aleph_one, ord_aleph, ord_aleph, ord_aleph0] at h

/-- The ordinal in `part5` is below `ω₂`. -/
theorem part5_lt : ω_ (1 : Ordinal.{u}) * ω_ 1 + ω * ω < ω_ 2 := by
  have h1 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by exact_mod_cast (show (1 : ℕ) < 2 by decide))
  have h2 : ω < ω_ (2 : Ordinal.{u}) := (omega0_le_omega 1).trans_lt h1
  exact isPrincipal_add_omega 2 (isPrincipal_mul_omega 2 h1 h1) (isPrincipal_mul_omega 2 h2 h2)

#print axioms theoremC
#print axioms not_arrow_square
#print axioms part5
#print axioms part5_lt

end T1172
