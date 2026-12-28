import T1172.BHT.Thin

/-!
Trees of ordinals with branching `K` (a well-order of type `κ`), their ideals, and the notion of
a well-formed tree.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

/-- Trees: a leaf carries a point of `W`; an inner node carries a point of `W` (its top) and a
`K`-sequence of subtrees. -/
inductive Nd (W K : Type u) : Type u
  | leaf (x : W) : Nd W K
  | lim (d : W) (c : K → Nd W K) : Nd W K

namespace Nd
variable {W K : Type u}

/-- The top point. -/
def top : Nd W K → W
  | leaf x => x
  | lim d _ => d

/-- All points occurring in the tree. -/
def tops : Nd W K → Set W
  | leaf x => {x}
  | lim d c => insert d (⋃ i, (c i).tops)

lemma top_mem (η : Nd W K) : η.top ∈ η.tops := by
  cases η with
  | leaf x => exact mem_singleton x
  | lim d c => exact mem_insert _ _

/-- All branches have length `n`. -/
def Ht : ℕ → Nd W K → Prop
  | 0, leaf _ => True
  | n + 1, lim _ c => ∀ i, Ht n (c i)
  | _, _ => False

variable [LinearOrder K]

/-- The set `X` is small on the tree: iterated ideal of bounded sets. -/
def Sm (X : Set W) : Nd W K → Prop
  | leaf x => x ∉ X
  | lim _ c => ∃ i₀, ∀ i ≥ i₀, (c i).Sm X

lemma Sm.mono {X Y : Set W} {η : Nd W K} (h : η.Sm Y) (hXY : X ⊆ Y) : η.Sm X := by
  induction η with
  | leaf x => exact fun hx => h (hXY hx)
  | lim d c ih =>
    obtain ⟨i₀, hi⟩ := h
    exact ⟨i₀, fun i hii => ih i (hi i hii)⟩

lemma not_sm_univ [Nonempty K] (η : Nd W K) : ¬ η.Sm Set.univ := by
  induction η with
  | leaf x => exact fun hx => hx (mem_univ x)
  | lim d c ih =>
    rintro ⟨i₀, hi⟩
    exact ih i₀ (hi i₀ le_rfl)

/-- A positive set is not contained in a small set. -/
lemma exists_of_not_sm {X D : Set W} {η : Nd W K} (h1 : ¬ η.Sm X) (h2 : η.Sm D) :
    ∃ w ∈ X, w ∉ D ∧ w ∈ η.tops := by
  induction η with
  | leaf x =>
    refine ⟨x, ?_, h2, mem_singleton x⟩
    by_contra h
    exact h1 h
  | lim d c ih =>
    obtain ⟨i₀, hi⟩ := h2
    have h3 : ∃ i ≥ i₀, ¬ (c i).Sm X := by
      by_contra h
      push Not at h
      exact h1 ⟨i₀, h⟩
    obtain ⟨i, hi1, hi2⟩ := h3
    obtain ⟨w, hw1, hw2, hw3⟩ := ih i hi2 (hi i hi1)
    exact ⟨w, hw1, hw2, mem_insert_of_mem _ (mem_iUnion.2 ⟨i, hw3⟩)⟩

lemma sm_iUnion [WellFoundedLT K] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hK : typeLT K = κ.ord)
    {ι : Type u} (hι : #ι < κ) {X : ι → Set W} {η : Nd W K} (h : ∀ j, η.Sm (X j)) :
    η.Sm (⋃ j, X j) := by
  induction η with
  | leaf x =>
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact h j hj
  | lim d c ih =>
    choose i₀ hi using h
    obtain ⟨b, hb⟩ := boundedF hκ hK hι i₀
    exact ⟨b, fun i hbi => ih i fun j => hi j i ((hb j).le.trans hbi)⟩

/-- `Le η' η`: the tree `η'` arises from `η` by passing to subsequences at all nodes. -/
inductive Le : Nd W K → Nd W K → Prop
  | leaf (x : W) : Le (leaf x) (leaf x)
  | lim (d : W) (c' c : K → Nd W K) (φ : K → K) (hφ : ∀ i, i ≤ φ i)
      (h : ∀ i, Le (c' i) (c (φ i))) : Le (lim d c') (lim d c)

lemma Le.refl (η : Nd W K) : Le η η := by
  induction η with
  | leaf x => exact Le.leaf x
  | lim d c ih => exact Le.lim d c c id (fun i => le_rfl) ih

lemma Le.trans {a b c : Nd W K} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  induction h1 generalizing c with
  | leaf x => exact h2
  | lim d c' c₁ φ hφ h ih =>
    cases h2 with
    | lim _ _ c₂ ψ hψ h' =>
      exact Le.lim d c' c₂ (ψ ∘ φ) (fun i => (hφ i).trans (hψ _)) fun i => ih i (h' (φ i))

lemma Le.top {a b : Nd W K} (h : Le a b) : a.top = b.top := by
  cases h <;> rfl

lemma Le.sm {a b : Nd W K} (h : Le a b) {X : Set W} (hb : b.Sm X) : a.Sm X := by
  induction h with
  | leaf x => exact hb
  | lim d c' c φ hφ h ih =>
    obtain ⟨i₀, hi⟩ := hb
    exact ⟨i₀, fun i hii => ih i (hi (φ i) (le_trans hii (hφ i)))⟩

end Nd

open Nd

section
variable {W K : Type u} [LinearOrder W] [LinearOrder K]
variable (e : W ≃ Nd W K) (r : W → W → Prop)

/-- The points that are joined to `b` in the second colour (only `x < b` matters). -/
def Bl (b : W) : Set W := {x | ¬ r x b}

/-- `b` is joined in the first colour to almost all points of the tree. -/
def RO (b : W) (η : Nd W K) : Prop := η.Sm (Bl r b)

/-- Closure points of the enumeration `e` of all trees. -/
def Clp (t : W) : Prop :=
  (∀ x < t, e.symm (leaf x) < t) ∧ ∀ l < t, ∀ d c, e l = lim d c → ∀ i, e.symm (c i) < t

/-- `b` is almost red to a tree of index below `b` from which `η` arises by thinning out. -/
def Str (b : W) (η : Nd W K) : Prop := ∃ l < b, Nd.Le η (e l) ∧ RO r b (e l)

/-- Well-formed trees. -/
def WF : Nd W K → Prop
  | leaf x => Clp e x
  | lim d c => Clp e d ∧ (∀ i, WF (c i)) ∧ (∀ i, (c i).top < d) ∧
      (∀ i j, i < j → ∀ t ∈ (c j).tops, (c i).top < t) ∧ (∀ i, Str e r d (c i)) ∧
      ∀ l < d, ∃ i₀, ∀ i ≥ i₀, l < (c i).top ∧ (RO r (c i).top (e l) ↔ RO r d (e l))

variable {e r}

lemma Str.ro {b : W} {η : Nd W K} (h : Str e r b η) : RO r b η := by
  obtain ⟨l, -, h1, h2⟩ := h
  exact h1.sm h2

lemma ro_leaf {b x : W} : RO r b (leaf x : Nd W K) ↔ r x b := by
  change ¬ ¬ r x b ↔ r x b
  exact not_not

lemma WF.clp {η : Nd W K} (h : WF e r η) : Clp e η.top := by
  cases η with
  | leaf x => exact h
  | lim d c => exact h.1

lemma WF.le_top {η : Nd W K} (h : WF e r η) : ∀ t ∈ η.tops, t ≤ η.top := by
  induction η with
  | leaf x => intro t ht; exact (mem_singleton_iff.1 ht).le
  | lim d c ih =>
    intro t ht
    rcases mem_insert_iff.1 ht with h1 | h1
    · exact h1.le
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact (ih i (h.2.1 i) t hi).trans (h.2.2.1 i).le

/-- Thinning out at the top node. -/
lemma WF.sub [WellFoundedLT K] {d : W} {c c' : K → Nd W K} (h : WF e r (lim d c)) {φ : K → K}
    (hφ : StrictMono φ) (h1 : ∀ i, Nd.Le (c' i) (c (φ i))) (h2 : ∀ i, WF e r (c' i))
    (h3 : ∀ i, (c' i).tops ⊆ (c (φ i)).tops) : WF e r (lim d c') := by
  refine ⟨h.1, h2, fun i => ?_, fun i j hij t ht => ?_, fun i => ?_, fun l hl => ?_⟩
  · rw [(h1 i).top]; exact h.2.2.1 _
  · rw [(h1 i).top]; exact h.2.2.2.1 _ _ (hφ hij) t (h3 j ht)
  · obtain ⟨l, hl, h4, h5⟩ := h.2.2.2.2.1 (φ i)
    exact ⟨l, hl, (h1 i).trans h4, h5⟩
  · obtain ⟨i₀, hi⟩ := h.2.2.2.2.2 l hl
    refine ⟨i₀, fun i hii => ?_⟩
    rw [(h1 i).top]
    exact hi (φ i) (le_trans hii (le_of_strictMonoK hφ i))

lemma tops_sub {d : W} {c c' : K → Nd W K} {φ : K → K}
    (h3 : ∀ i, (c' i).tops ⊆ (c (φ i)).tops) : (lim d c').tops ⊆ (lim d c).tops := by
  rintro t ht
  rcases mem_insert_iff.1 ht with h1 | h1
  · exact h1 ▸ mem_insert _ _
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact mem_insert_of_mem _ (mem_iUnion.2 ⟨φ i, h3 i hi⟩)

/-- Restriction of a well-formed tree to a positive set. -/
lemma restr [WellFoundedLT K] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hK : typeLT K = κ.ord)
    {η : Nd W K} (hη : WF e r η) {Y : Set W} (hY : ¬ η.Sm Y) :
    ∃ η', Nd.Le η' η ∧ WF e r η' ∧ η'.tops ⊆ η.tops ∧ (∀ X, η.Sm (X ∩ Y) → η'.Sm X) ∧
      ∀ n, Ht n η → Ht n η' := by
  induction η with
  | leaf x =>
    refine ⟨leaf x, Nd.Le.leaf x, hη, Subset.rfl, fun X hX hx => hX ⟨hx, ?_⟩, fun n h => h⟩
    by_contra h
    exact hY h
  | lim d c ih =>
    obtain ⟨φ, hφ, hφ'⟩ := exists_strictMono_seq hκ hK (fun _ j => ¬ (c j).Sm Y) (by
      intro _ b
      by_contra h
      push Not at h
      exact hY ⟨b, h⟩)
    choose c' h1 h2 h3 h4 h5 using fun i => ih (φ i) (hη.2.1 _) (hφ' i)
    refine ⟨lim d c', Nd.Le.lim d c' c φ (le_of_strictMonoK hφ) h1, hη.sub hφ h1 h2 h3,
      tops_sub h3, ?_, ?_⟩
    · rintro X ⟨i₀, hi⟩
      exact ⟨i₀, fun i hii => h4 i X (hi (φ i) (le_trans hii (le_of_strictMonoK hφ i)))⟩
    · intro n hn
      cases n with
      | zero => exact hn.elim
      | succ n => exact fun i => h5 i n (hn (φ i))

/-- If the top of a well-formed tree is joined to `z` in the second colour then so are almost all
points of the tree. -/
lemma co_small [WellFoundedLT K] {η : Nd W K} (hη : WF e r η) {z : W} (hz : z < η.top)
    (hb : ¬ r z η.top) : η.Sm {w | ¬ (z < w ∧ ¬ r z w)} := by
  induction η with
  | leaf x => exact fun h => h ⟨hz, hb⟩
  | lim d c ih =>
    obtain ⟨i₀, hi⟩ := hη.2.2.2.2.2 z hz
    obtain ⟨i₁, hi'⟩ := hη.2.2.2.2.2 _ (hη.1.1 z hz)
    refine ⟨max i₀ i₁, fun i hii => ih i (hη.2.1 i) (hi i ((le_max_left _ _).trans hii)).1 ?_⟩
    have h1 := (hi' i ((le_max_right _ _).trans hii)).2
    rw [Equiv.apply_symm_apply, ro_leaf, ro_leaf] at h1
    exact fun h => hb (h1.1 h)

/-- Almost every point is a closure point. -/
lemma thin_not_clp [WellFoundedLT W] [WellFoundedLT K] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hW : typeLT W = (succ κ).ord) (hK : typeLT K = κ.ord) (e : W ≃ Nd W K) :
    NS κ {t | ¬ Clp e t} := by
  have hs : ∀ a : W, ∃ b, a < b := fun a => by
    obtain ⟨b, hb⟩ := bounded hκ.aleph0_le hW {a}
      (by rw [mk_singleton]; exact one_le_aleph0.trans hκ.aleph0_le)
    exact ⟨b, hb a rfl⟩
  have h1 : NS κ {t | ∃ x < t, t ∈ {t : W | t ≤ e.symm (leaf x)}} := by
    refine thin_diag hκ hW fun x => ?_
    obtain ⟨b, hb⟩ := hs (e.symm (leaf x))
    exact thin_of_bounded b fun a ha => lt_of_le_of_lt ha hb
  have h2 : NS κ {t | ∃ l < t, t ∈ {t : W | ∃ d c, e l = lim d c ∧ ∃ i, t ≤ e.symm (c i)}} := by
    refine thin_diag hκ hW fun l => ?_
    cases hl : e l with
    | leaf x =>
      refine thin_of_bounded l ?_
      rintro a ⟨d, c, h, -⟩
      cases h
    | lim d c =>
      obtain ⟨b, hb⟩ := bounded hκ.aleph0_le hW (Set.range fun i => e.symm (c i))
        (mk_range_le.trans (mk_of_type' hK).le)
      refine thin_of_bounded b ?_
      rintro a ⟨d', c', h, i, hi⟩
      cases h
      exact lt_of_le_of_lt hi (hb _ ⟨i, rfl⟩)
  refine (thin_union hκ hW h1 h2).mono fun t ht => ?_
  by_contra hcon
  refine ht ⟨fun x hx => ?_, fun l hl d c hlc i => ?_⟩
  · by_contra h
    exact hcon (Or.inl ⟨x, hx, not_lt.1 h⟩)
  · by_contra h
    exact hcon (Or.inr ⟨l, hl, d, c, hlc, i, not_lt.1 h⟩)

end

end T1172
