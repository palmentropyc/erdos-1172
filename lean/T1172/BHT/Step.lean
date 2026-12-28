import T1172.BHT.Node

/-!
The two induction steps.  `PB C` says: for every non-thin set `T` there is a tree of the class `C`
with all its points in `T` which is almost red to a non-thin set of points of `T`.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172
open Nd

section
variable {W K : Type u} [LinearOrder W] [LinearOrder K] [WellFoundedLT W] [WellFoundedLT K]
variable {κ : Cardinal.{u}} (e : W ≃ Nd W K) (r : W → W → Prop)

/-- The induction hypothesis for a class `C` of trees. -/
def PB (κ : Cardinal.{u}) (C : Nd W K → Prop) : Prop :=
  ∀ T : Set W, ¬ NS κ T → ∃ η, C η ∧ WF e r η ∧ η.tops ⊆ T ∧ ¬ NS κ {b ∈ T | RO r b η}

variable {e r}

omit [WellFoundedLT K] in
lemma press_pattern (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {S : Set W}
    (hS : ¬ NS κ S) (L : W → Set W) (hL : ∀ a ∈ S, L a ⊆ Iio a ∧ #(L a) < κ) :
    ∃ S' ⊆ S, ¬ NS κ S' ∧ ∀ a ∈ S', ∀ b ∈ S', L a = L b ∧
      ∀ l ∈ L a, (RO r a (e l) ↔ RO r b (e l)) := by
  obtain ⟨p, hp⟩ := press hκ hW hS (fun a => [L a, {l ∈ L a | RO r a (e l)}]) (by
    intro a ha M hM
    rcases List.mem_cons.1 hM with h | h
    · subst h; exact hL a ha
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨fun x hx => (hL a ha).1 hx.1,
        (mk_le_mk_of_subset fun x hx => hx.1).trans_lt (hL a ha).2⟩)
  refine ⟨_, fun a ha => ha.1, hp, ?_⟩
  rintro a ⟨-, ha⟩ b ⟨-, hb⟩
  have h1 := ha.trans hb.symm
  simp only [List.cons.injEq, and_true] at h1
  refine ⟨h1.1, fun l hl => ?_⟩
  have h2 : l ∈ {l ∈ L a | RO r a (e l)} ↔ l ∈ {l ∈ L b | RO r b (e l)} := by rw [h1.2]
  have hl' : l ∈ L b := h1.1 ▸ hl
  exact ⟨fun h => (h2.1 ⟨hl, h⟩).2, fun h => (h2.2 ⟨hl', h⟩).2⟩

/-- `η` is a good candidate for the next subtree below `d`. -/
def Wit (e : W ≃ Nd W K) (r : W → W → Prop) (C : Nd W K → Prop) (T : Set W) (d : W) (L : Set W)
    (η : Nd W K) : Prop :=
  C η ∧ WF e r η ∧ η.tops ⊆ T ∧ e.symm η < d ∧ η.top < d ∧ RO r d η ∧
    ∀ t ∈ η.tops, ∀ l ∈ L, l < t ∧ (RO r t (e l) ↔ RO r d (e l))

omit [WellFoundedLT K] in
lemma thin_bad (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) {C : Nd W K → Prop}
    (hC : PB e r κ C) (T : Set W) :
    NS κ {d ∈ T | ∃ L : Set W, L ⊆ Iio d ∧ #L < κ ∧ ¬ ∃ η, Wit e r C T d L η} := by
  classical
  by_contra hcon
  let B : Set W := {d ∈ T | ∃ L : Set W, L ⊆ Iio d ∧ #L < κ ∧ ¬ ∃ η, Wit e r C T d L η}
  let L : W → Set W := fun d => if h : d ∈ B then h.2.choose else ∅
  have hL : ∀ d, ∀ h : d ∈ B, L d ⊆ Iio d ∧ #(L d) < κ ∧ ¬ ∃ η, Wit e r C T d (L d) η := by
    intro d h
    have h1 : L d = h.2.choose := dite_eq_left h
    rw [h1]
    exact h.2.choose_spec
  obtain ⟨S, hS1, hS2, hS3⟩ := press_pattern (e := e) (r := r) hκ hW hcon L
    (fun a ha => ⟨(hL a ha).1, (hL a ha).2.1⟩)
  obtain ⟨η, h1, h2, h3, h4⟩ := hC S hS2
  obtain ⟨d, hd, hd'⟩ := nonthin_nonempty hκ hW
    (nonthin_above hκ hW (nonthin_above hκ hW h4 (e.symm η)) η.top)
  refine (hL d (hS1 hd.1.1)).2.2 ⟨η, h1, h2, fun t ht => (hS1 (h3 ht)).1, hd.2, hd', hd.1.2, ?_⟩
  intro t ht l hl
  have h5 := hS3 t (h3 ht) d hd.1.1
  have hl' : l ∈ L t := by rw [h5.1]; exact hl
  exact ⟨(hL t (hS1 (h3 ht))).1 hl', h5.2 l hl'⟩

/-- **First step.** Almost every closure point `d` of `T` is the top of a well-formed tree with
points in `T`, whose `i`-th subtree is of class `C (h i)`. -/
lemma stepA (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord)
    {C : ℕ → Nd W K → Prop} (hC : ∀ n, PB e r κ (C n)) (h : K → ℕ) (T : Set W) :
    NS κ {d ∈ T | Clp e d ∧ ¬ ∃ c : K → Nd W K, WF e r (lim d c) ∧ (∀ i, C (h i) (c i)) ∧
      (lim d c).tops ⊆ T} := by
  refine (thin_iUnion_nat hκ hW fun n => thin_bad hκ hW (hC n) T).mono ?_
  rintro d ⟨hdT, hd, hdc⟩
  by_contra hcon
  have hg : ∀ n, ∀ L : Set W, L ⊆ Iio d → #L < κ → ∃ η, Wit e r (C n) T d L η := by
    intro n L h1 h2
    by_contra h3
    exact hcon (mem_iUnion.2 ⟨n, hdT, L, h1, h2, h3⟩)
  refine hdc ?_
  have hne := nonemptyK hκ hK
  have hne' : Nonempty (Iio d) := by
    obtain ⟨η, hη⟩ := hg 0 ∅ (empty_subset _) (by simpa using hκ.pos)
    exact ⟨⟨η.top, hη.2.2.2.2.1⟩⟩
  obtain ⟨f, hf⟩ := exists_surj hK (β := Iio d) (mk_Iio_le hW d)
  have : Nonempty (Nd W K) := ⟨leaf d⟩
  obtain ⟨c, hc⟩ := exists_rec (K := K) (X := Nd W K)
    (fun i s η => Wit e r (C (h i)) T d
      ((fun j => (f j : W)) '' Iic i ∪ (fun j => (s j).top) '' Iio i) η)
    (by
      intro k s s' x hs hx
      have h1 : (fun j => (s j).top) '' Iio k = (fun j => (s' j).top) '' Iio k :=
        Set.image_congr fun j hj => by rw [hs j hj]
      rw [← h1]; exact hx)
    (by
      intro k s hs
      refine hg (h k) _ ?_ ?_
      · rintro x (⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact (f j).2
        · exact (hs j hj).2.2.2.2.1
      · refine (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le ?_ ?_)
        · refine mk_image_le.trans_lt ?_
          rw [← Iio_insert]
          exact mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le (mk_Iio_lt' hK _)
            (one_lt_aleph0.trans_le hκ.aleph0_le))
        · exact mk_image_le.trans_lt (mk_Iio_lt' hK _))
  refine ⟨c, ⟨hd, fun i => (hc i).2.1, fun i => (hc i).2.2.2.2.1, fun i j hij t ht => ?_,
    fun i => ⟨e.symm (c i), (hc i).2.2.2.1, ?_, ?_⟩, fun l hl => ?_⟩, fun i => (hc i).1, ?_⟩
  · exact ((hc j).2.2.2.2.2.2 t ht _ (Or.inr ⟨i, hij, rfl⟩)).1
  · rw [Equiv.apply_symm_apply]; exact Nd.Le.refl _
  · rw [Equiv.apply_symm_apply]; exact (hc i).2.2.2.2.2.1
  · obtain ⟨j, hj⟩ := hf ⟨l, hl⟩
    refine ⟨j, fun i hi => (hc i).2.2.2.2.2.2 _ (Nd.top_mem _) l (Or.inl ⟨j, hi, ?_⟩)⟩
    simp only [hj]
  · rintro t ht
    rcases mem_insert_iff.1 ht with h1 | h1
    · exact h1 ▸ hdT
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact (hc i).2.2.1 hi

/-- Convergent sequences in a non-thin set. -/
lemma exists_conv (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord)
    {S : Set W} (hS : ¬ NS κ S) :
    ∃ a ∈ S, ∃ γ : K → W, (∀ i, γ i ∈ S ∧ γ i < a) ∧
      ∀ l < a, ∃ i₀, ∀ i ≥ i₀, l < γ i ∧ (RO r (γ i) (e l) ↔ RO r a (e l)) := by
  classical
  have hB : NS κ {d ∈ S | ∃ L : Set W, L ⊆ Iio d ∧ #L < κ ∧ ¬ ∃ g ∈ S, g < d ∧
      ∀ l ∈ L, l < g ∧ (RO r g (e l) ↔ RO r d (e l))} := by
    by_contra hcon
    let B : Set W := {d ∈ S | ∃ L : Set W, L ⊆ Iio d ∧ #L < κ ∧ ¬ ∃ g ∈ S, g < d ∧
      ∀ l ∈ L, l < g ∧ (RO r g (e l) ↔ RO r d (e l))}
    let L : W → Set W := fun d => if h : d ∈ B then h.2.choose else ∅
    have hL : ∀ d, ∀ h : d ∈ B, L d ⊆ Iio d ∧ #(L d) < κ ∧ ¬ ∃ g ∈ S, g < d ∧
        ∀ l ∈ L d, l < g ∧ (RO r g (e l) ↔ RO r d (e l)) := by
      intro d h
      have h1 : L d = h.2.choose := dite_eq_left h
      rw [h1]
      exact h.2.choose_spec
    obtain ⟨S', hS1, hS2, hS3⟩ := press_pattern (e := e) (r := r) hκ hW hcon L
      (fun a ha => ⟨(hL a ha).1, (hL a ha).2.1⟩)
    obtain ⟨g, hg⟩ := nonthin_nonempty hκ hW hS2
    obtain ⟨d, hd, hd'⟩ := nonthin_nonempty hκ hW (nonthin_above hκ hW hS2 g)
    refine (hL d (hS1 hd)).2.2 ⟨g, (hS1 hg).1, hd', fun l hl => ?_⟩
    have h5 := hS3 g hg d hd
    have hl' : l ∈ L g := by rw [h5.1]; exact hl
    exact ⟨(hL g (hS1 hg)).1 hl', h5.2 l hl'⟩
  obtain ⟨a, haS, ha⟩ := nonthin_nonempty hκ hW (nonthin_split hκ hW hS
    (A := {d | ∃ L : Set W, L ⊆ Iio d ∧ #L < κ ∧ ¬ ∃ g ∈ S, g < d ∧
      ∀ l ∈ L, l < g ∧ (RO r g (e l) ↔ RO r d (e l))}) hB)
  have hg : ∀ L : Set W, L ⊆ Iio a → #L < κ → ∃ g ∈ S, g < a ∧
      ∀ l ∈ L, l < g ∧ (RO r g (e l) ↔ RO r a (e l)) := by
    intro L h1 h2
    by_contra h3
    exact ha ⟨L, h1, h2, h3⟩
  have hne' : Nonempty (Iio a) := by
    obtain ⟨g, -, hg, -⟩ := hg ∅ (empty_subset _) (by simpa using hκ.pos)
    exact ⟨⟨g, hg⟩⟩
  obtain ⟨f, hf⟩ := exists_surj hK (β := Iio a) (mk_Iio_le hW a)
  have h1 : ∀ i : K, ∃ g ∈ S, g < a ∧
      ∀ l ∈ (fun j => (f j : W)) '' Iic i, l < g ∧ (RO r g (e l) ↔ RO r a (e l)) := by
    intro i
    refine hg _ ?_ ?_
    · rintro x ⟨j, -, rfl⟩; exact (f j).2
    · refine mk_image_le.trans_lt ?_
      rw [← Iio_insert]
      exact mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le (mk_Iio_lt' hK _)
        (one_lt_aleph0.trans_le hκ.aleph0_le))
  choose γ h2 h3 h4 using h1
  refine ⟨a, haS, γ, fun i => ⟨h2 i, h3 i⟩, fun l hl => ?_⟩
  obtain ⟨j, hj⟩ := hf ⟨l, hl⟩
  refine ⟨j, fun i hi => h4 i l ⟨j, hi, ?_⟩⟩
  simp only [hj]

/-- What is required of the ideals attached to the trees of a class `C`. -/
structure Good (e : W ≃ Nd W K) (r : W → W → Prop) (κ : Cardinal.{u}) (C : Nd W K → Prop)
    (J : Set W → Nd W K → Prop) : Prop where
  proper : ∀ η, C η → ¬ J Set.univ η
  pos : ∀ η X D, C η → ¬ J X η → η.Sm D → ∃ w ∈ X, w ∉ D ∧ w ∈ η.tops
  restr : ∀ η Y V, C η → WF e r η → ¬ J Y η → ¬ NS κ V → (∀ b ∈ V, J (Bl r b ∩ Y) η) →
    ∃ η', C η' ∧ WF e r η' ∧ η'.tops ⊆ η.tops ∧ ¬ NS κ {b ∈ V | RO r b η'}

/-- A set which is positive for cofinally many trees `H i`, whose tops converge to `a`, contains
a set of type `κ` which is homogeneous in the second colour. -/
lemma exists_blue (hκ : κ.IsRegular) (hK : typeLT K = κ.ord)
    {C : Nd W K → Prop} {J : Set W → Nd W K → Prop} (hJ : Good e r κ C J) {a : W}
    (ha : Clp e a) {γ : K → W} (hγ : ∀ i, γ i < a)
    (hγ' : ∀ l < a, ∃ i₀, ∀ i ≥ i₀, l < γ i ∧ (RO r (γ i) (e l) ↔ RO r a (e l)))
    {H : K → Nd W K} (hH : ∀ i, C (H i) ∧ WF e r (H i) ∧ (H i).top = γ i) {X : Set W}
    (hX : ∀ i₀, ∃ i ≥ i₀, ¬ J (X ∩ Bl r a) (H i)) :
    ∃ Z : Set W, Z ⊆ X ∩ Iio a ∧ Hom (fun x y => ¬ r x y) Z ∧ typeLT Z = κ.ord := by
  have : Nonempty W := ⟨a⟩
  obtain ⟨z, hz⟩ := exists_rec (K := K) (X := W)
    (fun k f x => x ∈ X ∩ Bl r a ∧ x < a ∧ ∀ j < k, f j < x ∧ ¬ r (f j) x)
    (by
      rintro k f g x hfg ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun j hj => by rw [← hfg j hj]; exact h3 j hj⟩)
    (by
      intro k f hf
      have h1 : ∀ j : Iio k, ∃ i₀, ∀ i ≥ i₀, f j < γ i ∧ ¬ r (f j) (γ i) := by
        intro j
        obtain ⟨i₀, hi⟩ := hγ' _ (hf j j.2).2.1
        obtain ⟨i₁, hi'⟩ := hγ' _ (ha.1 _ (hf j j.2).2.1)
        refine ⟨max i₀ i₁, fun i hii => ⟨(hi i ((le_max_left _ _).trans hii)).1, ?_⟩⟩
        have h1 := (hi' i ((le_max_right _ _).trans hii)).2
        rw [Equiv.apply_symm_apply, ro_leaf, ro_leaf] at h1
        exact fun h => (hf j j.2).1.2 (h1.1 h)
      choose i₀ hi₀ using h1
      obtain ⟨b, hb⟩ := boundedF hκ hK (mk_Iio_lt' hK k) i₀
      obtain ⟨i, hi, hi'⟩ := hX b
      obtain ⟨w, hw1, hw2, hw3⟩ := hJ.pos (H i) (X ∩ Bl r a)
        (⋃ j : Iio k, {w | ¬ (f j < w ∧ ¬ r (f j) w)}) (hH i).1 hi'
        (Nd.sm_iUnion hκ hK (mk_Iio_lt' hK k) fun j => co_small (hH i).2.1
          (by rw [(hH i).2.2]; exact (hi₀ j i ((hb j).le.trans hi)).1)
          (by rw [(hH i).2.2]; exact (hi₀ j i ((hb j).le.trans hi)).2))
      refine ⟨w, hw1, ?_, fun j hj => ?_⟩
      · have h2 := (hH i).2.1.le_top w hw3
        rw [(hH i).2.2] at h2
        exact h2.trans_lt (hγ i)
      · by_contra h
        exact hw2 (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩))
  have hmono : StrictMono z := fun i j hij => ((hz j).2.2 i hij).1
  refine ⟨Set.range z, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact ⟨(hz k).1.1, (hz k).2.1⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact ((hz j).2.2 i (hmono.lt_iff_lt.1 hij)).2
  · rw [type_range _ hmono, hK]

omit [LinearOrder K] [WellFoundedLT K] in
lemma two_le_type_pair {b b' : W} (h : b < b') : (2 : Ordinal.{u}) ≤ typeLT ({b, b'} : Set W) := by
  have h1 : (2 : Cardinal.{u}) ≤ #({b, b'} : Set W) := by
    rw [mk_insert (by simpa using h.ne), mk_singleton, one_add_one_eq_two]
  exact Ordinal.ofNat_le_card.1 h1

/-- **Second step.** From trees at almost all points of `T` to `PB`. -/
lemma stepB (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord)
    (hblue : ∀ Z : Set W, Hom (fun x y => ¬ r x y) Z → ¬ κ.ord + 2 ≤ typeLT Z)
    (hred : ∀ Z : Set W, Hom r Z → NS κ Z)
    {C : Nd W K → Prop} {J : Set W → Nd W K → Prop} (hJ : Good e r κ C J)
    {T T₀ : Set W} (hT : ¬ NS κ T) {H : W → Nd W K}
    (hH : ∀ d ∈ T, C (H d) ∧ WF e r (H d) ∧ (H d).top = d ∧ (H d).tops ⊆ T₀) :
    ∃ η, C η ∧ WF e r η ∧ η.tops ⊆ T₀ ∧ ¬ NS κ {b ∈ T | RO r b η} := by
  -- a uniform way to finish
  have fin : ∀ d ∈ T, ∀ Y V : Set W, V ⊆ T → ¬ J Y (H d) → ¬ NS κ V →
      (∀ b ∈ V, J (Bl r b ∩ Y) (H d)) →
      ∃ η, C η ∧ WF e r η ∧ η.tops ⊆ T₀ ∧ ¬ NS κ {b ∈ T | RO r b η} := by
    intro d hd Y V hVT h1 h2 h3
    obtain ⟨η, h4, h5, h6, h7⟩ := hJ.restr (H d) Y V (hH d hd).1 (hH d hd).2.1 h1 h2 h3
    exact ⟨η, h4, h5, h6.trans (hH d hd).2.2.2, fun h => h7 (h.mono fun b hb => ⟨hVT hb.1, hb.2⟩)⟩
  by_cases h1 : ∃ d ∈ T, ¬ NS κ {b ∈ T | J (Bl r b) (H d)}
  · obtain ⟨d, hd, h2⟩ := h1
    exact fin d hd Set.univ _ (fun b hb => hb.1) (hJ.proper _ (hH d hd).1) h2
      fun b hb => by rw [inter_univ]; exact hb.2
  push Not at h1
  have hT2 : ¬ NS κ {b ∈ T | b ∉ {b | ∃ d < b, b ∈ {b | d ∈ T ∧ b ∈ T ∧ J (Bl r b) (H d)}}} := by
    refine nonthin_split hκ hW hT ((thin_diag hκ hW (Z := fun d =>
      {b | d ∈ T ∧ b ∈ T ∧ J (Bl r b) (H d)}) fun d => ?_).mono fun b hb => hb.2)
    by_cases hd : d ∈ T
    · exact (h1 d hd).mono fun b hb => ⟨hb.2.1, hb.2.2⟩
    · exact thin_of_bounded d fun b hb => absurd hb.1 hd
  set T2 := {b ∈ T | b ∉ {b | ∃ d < b, b ∈ {b | d ∈ T ∧ b ∈ T ∧ J (Bl r b) (H d)}}} with hT2def
  have hT2' : ∀ b ∈ T2, ∀ d ∈ T, d < b → ¬ J (Bl r b) (H d) := by
    intro b hb d hd hdb h
    exact hb.2 ⟨d, hdb, hd, hb.1, h⟩
  obtain ⟨a, haT, γ, hγ1, hγ2⟩ := exists_conv (e := e) (r := r) hκ hW hK hT2
  have haC : Clp e a := by
    have h2 := (hH a haT.1).2.1.clp
    rwa [(hH a haT.1).2.2.1] at h2
  have hHγ : ∀ i, C (H (γ i)) ∧ WF e r (H (γ i)) ∧ (H (γ i)).top = γ i := fun i =>
    ⟨(hH _ (hγ1 i).1.1).1, (hH _ (hγ1 i).1.1).2.1, (hH _ (hγ1 i).1.1).2.2.1⟩
  let Pos : Set W → Prop := fun X => ∀ i₀, ∃ i ≥ i₀, ¬ J (X ∩ Bl r a) (H (γ i))
  -- two points joined in the second colour have a common neighbourhood that is not positive
  have hpair : ∀ b b', a < b → b < b' → ¬ r b b' → ¬ Pos (Bl r b ∩ Bl r b') := by
    intro b b' hab hbb hr hpos
    obtain ⟨Z, hZ1, hZ2, hZ3⟩ := exists_blue hκ hK hJ haC (fun i => (hγ1 i).2) hγ2 hHγ hpos
    refine hblue (Z ∪ {b, b'}) ?_ ?_
    · rintro x (hx | hx) y (hy | hy) hxy
      · exact hZ2 x hx y hy hxy
      · rcases hy with rfl | rfl
        · exact (hZ1 hx).1.1
        · exact (hZ1 hx).1.2
      · have h2 : y < a := (hZ1 hy).2
        rcases hx with rfl | rfl
        · exact absurd (hxy.trans h2) hab.not_gt
        · exact absurd (hxy.trans h2) (hab.trans hbb).not_gt
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy (lt_irrefl _)
        · exact hr
        · exact absurd hxy hbb.not_gt
        · exact absurd hxy (lt_irrefl _)
    · refine add_le_type_union ?_ hZ3.ge (two_le_type_pair hbb)
      intro x hx y hy
      have h2 : x < a := (hZ1 hx).2
      rcases hy with rfl | rfl
      · exact h2.trans hab
      · exact h2.trans (hab.trans hbb)
  -- a positive set whose trace on many neighbourhoods is not positive
  have key : ∃ X V : Set W, V ⊆ T2 ∧ ¬ NS κ V ∧ Pos X ∧ ∀ b ∈ V, ¬ Pos (X ∩ Bl r b) := by
    by_cases hD : NS κ {b ∈ T2 | b ∈ {b | a < b ∧ Pos (Bl r b)}}
    · refine ⟨Set.univ, _, fun b hb => hb.1.1,
        nonthin_above hκ hW (nonthin_split hκ hW hT2 hD) a, ?_, ?_⟩
      · intro i₀
        refine ⟨i₀, le_rfl, ?_⟩
        rw [univ_inter]
        exact hT2' a haT _ (hγ1 i₀).1.1 (hγ1 i₀).2
      · rintro b ⟨⟨-, h2⟩, h3⟩ h4
        rw [univ_inter] at h4
        exact h2 ⟨h3, h4⟩
    · set D := {b ∈ T2 | b ∈ {b | a < b ∧ Pos (Bl r b)}} with hDdef
      by_cases hD2 : ∃ b ∈ D, ¬ NS κ {b' ∈ D | b < b' ∧ ¬ r b b'}
      · obtain ⟨b, hb, h2⟩ := hD2
        exact ⟨Bl r b, _, fun b' hb' => hb'.1.1, h2, hb.2.2,
          fun b' hb' => hpair b b' hb.2.1 hb'.2.1 hb'.2.2⟩
      · push Not at hD2
        exfalso
        have h2 : ¬ NS κ {b' ∈ D | b' ∉ {b' | ∃ b < b', b' ∈ {b' | b ∈ D ∧ b' ∈ D ∧ b < b' ∧
            ¬ r b b'}}} := by
          refine nonthin_split hκ hW hD ((thin_diag hκ hW (Z := fun b =>
            {b' | b ∈ D ∧ b' ∈ D ∧ b < b' ∧ ¬ r b b'}) fun b => ?_).mono fun b hb => hb.2)
          by_cases hb : b ∈ D
          · exact (hD2 b hb).mono fun b' hb' => ⟨hb'.2.1, hb'.2.2⟩
          · exact thin_of_bounded b fun b' hb' => absurd hb'.1 hb
        refine h2 (hred _ ?_)
        intro b hb b' hb' hbb
        by_contra h3
        exact hb'.2 ⟨b, hbb, hb.1, hb'.1, hbb, h3⟩
  obtain ⟨X, V, hV1, hV2, hX, hV3⟩ := key
  have h3 : ∀ b ∈ V, ∃ i, ¬ J (X ∩ Bl r a) (H (γ i)) ∧
      J (Bl r b ∩ (X ∩ Bl r a)) (H (γ i)) := by
    intro b hb
    have h4 := hV3 b hb
    simp only [Pos] at h4
    push Not at h4
    obtain ⟨i₀, hi₀⟩ := h4
    obtain ⟨i, hi, hi'⟩ := hX i₀
    refine ⟨i, hi', ?_⟩
    have h5 := hi₀ i hi
    have h6 : X ∩ Bl r b ∩ Bl r a = Bl r b ∩ (X ∩ Bl r a) := by
      ext x; simp only [mem_inter_iff]; tauto
    rwa [h6] at h5
  obtain ⟨i, hi⟩ : ∃ i, ¬ NS κ {b ∈ V | ¬ J (X ∩ Bl r a) (H (γ i)) ∧
      J (Bl r b ∩ (X ∩ Bl r a)) (H (γ i))} := by
    by_contra hcon
    push Not at hcon
    refine hV2 ((thin_iUnion hκ hW (mk_of_type' hK).le hcon).mono fun b hb => ?_)
    obtain ⟨i, hi⟩ := h3 b hb
    exact mem_iUnion.2 ⟨i, hb, hi⟩
  obtain ⟨b, hb⟩ := nonthin_nonempty hκ hW hi
  exact fin _ (hγ1 i).1.1 _ _ (fun b hb => (hV1 hb.1).1) hb.2.1 hi fun b hb => hb.2.2

/-- The class of single points. -/
lemma pb_zero (hκ : κ.IsRegular) (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord)
    (hblue : ∀ Z : Set W, Hom (fun x y => ¬ r x y) Z → ¬ κ.ord + 2 ≤ typeLT Z) :
    PB e r κ (Nd.Ht 0) := by
  intro T hT
  have hT1 := nonthin_split hκ hW hT (A := {t | ¬ Clp e t})
    ((thin_not_clp hκ hW hK e).mono fun t ht => ht.2)
  set T1 := {t ∈ T | t ∉ {t | ¬ Clp e t}} with hT1def
  by_contra hcon
  have h1 : ∀ x ∈ T1, NS κ {b ∈ T1 | r x b} := by
    intro x hx
    by_contra h2
    refine hcon ⟨leaf x, trivial, not_not.1 hx.2, singleton_subset_iff.2 hx.1, fun h3 => h2 ?_⟩
    exact h3.mono fun b hb => ⟨hb.1.1, ro_leaf.2 hb.2⟩
  have h2 : ¬ NS κ {b ∈ T1 | b ∉ {b | ∃ x < b, b ∈ {b | x ∈ T1 ∧ b ∈ T1 ∧ r x b}}} := by
    refine nonthin_split hκ hW hT1 ((thin_diag hκ hW (Z := fun x =>
      {b | x ∈ T1 ∧ b ∈ T1 ∧ r x b}) fun x => ?_).mono fun b hb => hb.2)
    by_cases hx : x ∈ T1
    · exact (h1 x hx).mono fun b hb => ⟨hb.2.1, hb.2.2⟩
    · exact thin_of_bounded x fun b hb => absurd hb.1 hx
  refine hblue _ ?_ ((ord_add_le hκ le_rfl (ν := 2) ?_).trans
    (type_of_card hW (nonthin_card hκ hW h2)).ge)
  · intro x hx b hb hxb h3
    exact hb.2 ⟨x, hxb, hx.1, hb.1, h3⟩
  · have : (2 : Ordinal.{u}).card = 2 := by simp
    rw [this]
    exact (natCast_lt_aleph0 (n := 2)).trans_le hκ.aleph0_le

end

end T1172
