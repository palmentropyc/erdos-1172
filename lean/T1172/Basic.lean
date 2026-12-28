import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.Principal

/-!
Order-theoretic preliminaries: sets of prescribed order type, the partition relation,
bounded sets in a well-order of regular type, and a reflection lemma that plays the
role of Fodor's pressing-down lemma.
-/

open Ordinal Cardinal Set Order

universe u

namespace T1172

/-- `r` holds for all increasing pairs of `H`. -/
def Hom {W : Type u} [LinearOrder W] (r : W → W → Prop) (H : Set W) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a < b → r a b

/-- The ordinary partition relation `α → (β, γ)²`: for every colouring of the increasing
pairs of `α` with two colours (`r` = first colour, `¬ r` = second colour) there is a set of
order type `β` homogeneous in the first colour or a set of order type `γ` homogeneous in
the second colour. -/
def Arrow (α β γ : Ordinal.{u}) : Prop :=
  ∀ r : α.ToType → α.ToType → Prop,
    (∃ H : Set α.ToType, typeLT H = β ∧ ∀ a ∈ H, ∀ b ∈ H, a < b → r a b) ∨
    (∃ H : Set α.ToType, typeLT H = γ ∧ ∀ a ∈ H, ∀ b ∈ H, a < b → ¬ r a b)

section
variable {W : Type u} [LinearOrder W] [WellFoundedLT W]

omit [WellFoundedLT W] in
lemma Hom.mono {r : W → W → Prop} {H K : Set W} (h : Hom r K) (hHK : H ⊆ K) : Hom r H :=
  fun a ha b hb hab => h a (hHK ha) b (hHK hb) hab

lemma type_mono {H K : Set W} (h : H ⊆ K) : typeLT H ≤ typeLT K :=
  Ordinal.type_le_iff'.2 ⟨⟨⟨Set.inclusion h, Set.inclusion_injective h⟩, Iff.rfl⟩⟩

lemma card_type (H : Set W) : (typeLT H).card = #H := rfl

/-- A strictly increasing map gives a set of the right type. -/
lemma type_range {V : Type u} [LinearOrder V] [WellFoundedLT V] (f : V → W) (hf : StrictMono f) :
    typeLT (Set.range f) = typeLT V :=
  (hf.orderIso f).ordinalType_congr.symm

lemma exists_strictMono_of_le {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (h : typeLT V ≤ typeLT W) : ∃ f : V → W, StrictMono f := by
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 h
  exact ⟨f, fun a b hab => f.map_rel_iff.2 hab⟩

lemma le_type_of_strictMono {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (f : V → W) (hf : StrictMono f) : typeLT V ≤ typeLT W :=
  Ordinal.type_le_iff'.2 ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

/-- A set of type at least `β` contains a set of type exactly `β`. -/
lemma exists_subset_type {H : Set W} {β : Ordinal.{u}} (h : β ≤ typeLT H) :
    ∃ H' ⊆ H, typeLT H' = β := by
  rw [← type_toType β] at h
  obtain ⟨f, hf⟩ := exists_strictMono_of_le h
  have hg : StrictMono (fun x => (f x : W)) := fun a b hab => hf hab
  refine ⟨Set.range (fun x => (f x : W)), ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact (f x).2
  · rw [type_range _ hg, type_toType]

lemma exists_Iio_type {o : Ordinal.{u}} (h : o < typeLT W) : ∃ i : W, typeLT (Iio i) = o := by
  obtain ⟨i, hi⟩ := typein_surj (α := W) (· < ·) h
  exact ⟨i, hi⟩

lemma type_Iio_lt (i : W) : typeLT (Iio i) < typeLT W := typein_lt_type (α := W) (· < ·) i

lemma type_Iio_lt_Iio {i j : W} (h : i < j) : typeLT (Iio i) < typeLT (Iio j) :=
  (typein_lt_typein (α := W) (· < ·)).2 h

/-- Two sets, one after the other. -/
lemma add_le_type_union {H K : Set W} {α β : Ordinal.{u}} (h : ∀ x ∈ H, ∀ y ∈ K, x < y)
    (hα : α ≤ typeLT H) (hβ : β ≤ typeLT K) : α + β ≤ typeLT ↥(H ∪ K) := by
  refine (add_le_add hα hβ).trans ?_
  rw [← Ordinal.type_sum_lex]
  refine Ordinal.type_le_iff'.2 ⟨⟨⟨Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩)
    (fun y => ⟨y.1, Or.inr y.2⟩), ?_⟩, ?_⟩⟩
  · rintro (x | x) (y | y) hxy
    · have h1 := Subtype.ext_iff.1 hxy
      exact congrArg Sum.inl (Subtype.ext h1)
    · exact absurd (congrArg Subtype.val hxy) (h x.1 x.2 y.1 y.2).ne
    · exact absurd (congrArg Subtype.val hxy) (h y.1 y.2 x.1 x.2).ne'
    · have h1 := Subtype.ext_iff.1 hxy
      exact congrArg Sum.inr (Subtype.ext h1)
  · rintro (x | x) (y | y)
    · rw [Sum.lex_inl_inl]; exact Iff.rfl
    · exact ⟨fun _ => Sum.Lex.sep _ _, fun _ => h x.1 x.2 y.1 y.2⟩
    · constructor
      · intro hlt; exact absurd (show (x.1 : W) < y.1 from hlt) (h y.1 y.2 x.1 x.2).not_gt
      · intro hlt; cases hlt
    · rw [Sum.lex_inr_inr]; exact Iff.rfl

end

/-! ### Well-orders of type `(succ T).ord` -/

section
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] {T : Cardinal.{u}}

lemma mk_of_type (hW : typeLT W = (succ T).ord) : #W = succ T := by
  have := congrArg Ordinal.card hW
  simpa using this

lemma mk_Iio_le (hW : typeLT W = (succ T).ord) (a : W) : #(Iio a) ≤ T := by
  have h := mk_Iio_lt a (by rw [mk_of_type hW, hW])
  rw [mk_of_type hW] at h
  exact lt_succ_iff.1 h

lemma mk_Iic_le (hT : ℵ₀ ≤ T) (hW : typeLT W = (succ T).ord) (a : W) : #(Iic a) ≤ T := by
  rw [← Iio_insert]
  refine (mk_insert_le).trans ?_
  exact Cardinal.add_le_of_le hT (mk_Iio_le hW a) (one_le_aleph0.trans hT)

/-- Sets of size at most `T` are bounded. -/
lemma bounded (hT : ℵ₀ ≤ T) (hW : typeLT W = (succ T).ord) (S : Set W) (hS : #S ≤ T) :
    ∃ b, ∀ s ∈ S, s < b := by
  by_contra hcon
  push Not at hcon
  have hcov : (Set.univ : Set W) ⊆ ⋃ s : S, Iic (s : W) := by
    intro x _
    obtain ⟨s, hs, hx⟩ := hcon x
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  have h1 : #(Set.univ : Set W) ≤ T := by
    refine (mk_le_mk_of_subset hcov).trans ((mk_iUnion_le _).trans ?_)
    refine (mul_le_mul' hS (ciSup_le' fun s : S => mk_Iic_le hT hW (s : W))).trans ?_
    exact (mul_eq_self hT).le
  rw [mk_univ, mk_of_type hW] at h1
  exact absurd h1 (lt_succ T).not_ge

/-- A subset of full size has full type. -/
lemma type_of_card (hW : typeLT W = (succ T).ord) {X : Set W} (hX : #X = #W) :
    typeLT X = (succ T).ord := by
  apply le_antisymm
  · rw [← hW]; exact type_set_le X
  · rw [Cardinal.ord_le, card_type, hX, mk_of_type hW]

lemma card_eq_of_not_le (hW : typeLT W = (succ T).ord) {X : Set W} (hX : ¬ #X ≤ T) :
    #X = #W := by
  apply le_antisymm (mk_set_le X)
  rw [mk_of_type hW]
  exact succ_le_of_lt (not_le.1 hX)

/-- Removing a set of size at most `T` does not change the size. -/
lemma card_diff (hT : ℵ₀ ≤ T) (hW : typeLT W = (succ T).ord) {X S : Set W} (hX : #X = #W)
    (hS : #S ≤ T) : #(X \ S : Set W) = #W := by
  refine card_eq_of_not_le hW fun hle => ?_
  have : #X ≤ T := by
    refine (mk_le_mk_of_subset (show X ⊆ (X \ S) ∪ S from ?_)).trans
      ((mk_union_le _ _).trans (Cardinal.add_le_of_le hT hle hS))
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨hx, hs⟩
  rw [hX, mk_of_type hW] at this
  exact absurd this (lt_succ T).not_ge

/-- There are at most `T` subsets of `Iio b` of size less than `κ`. -/
lemma card_small_subsets {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) (hW : typeLT W = (succ T).ord) (b : W) :
    #{L : Set W | L ⊆ Iio b ∧ #L < κ} ≤ T := by
  have hT : ℵ₀ ≤ T := hκ.trans hκT
  have hcov : {L : Set W | L ⊆ Iio b ∧ #L < κ} ⊆
      ⋃ i : κ.ord.ToType, {L : Set W | L ⊆ Iio b ∧ #L ≤ #(Iio i)} := by
    rintro L ⟨h1, h2⟩
    have h3 : (#L).ord < typeLT κ.ord.ToType := by
      rw [type_toType]; exact ord_lt_ord.2 h2
    obtain ⟨i, hi⟩ := exists_Iio_type h3
    refine mem_iUnion.2 ⟨i, h1, ?_⟩
    rw [← card_type (Iio i), hi, card_ord]
  refine (mk_le_mk_of_subset hcov).trans ((mk_iUnion_le _).trans ?_)
  have h1 : #(κ.ord.ToType) ≤ T := by rw [mk_toType, card_ord]; exact hκT
  refine (mul_le_mul' h1 (ciSup_le' fun i => ?_)).trans (mul_eq_self hT).le
  have h2 : #(Iio i) < κ := by
    have h3 := type_Iio_lt i
    rw [type_toType, lt_ord, card_type] at h3
    exact h3
  refine (mk_bounded_subset_le (Iio b) _).trans ?_
  refine (Cardinal.power_le_power_right (max_le (mk_Iio_le hW b) hT)).trans (hpow _ h2)

/-- **Reflection lemma.** If every `a` has a witness `L ⊆ Iio a` of size less than `κ`,
then one and the same `L` is a witness for `#W` many `a`. -/
lemma reflect {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκT : κ ≤ T)
    (hpow : ∀ σ < κ, T ^ σ ≤ T) (hW : typeLT W = (succ T).ord)
    (P : W → Set W → Prop) (h : ∀ a, ∃ L ⊆ Iio a, #L < κ ∧ P a L) :
    ∃ L : Set W, #L < κ ∧ #{a | L ⊆ Iio a ∧ P a L} = #W := by
  classical
  have hT : ℵ₀ ≤ T := hκ.aleph0_le.trans hκT
  by_contra hcon
  push Not at hcon
  have hb : ∀ L : Set W, ∃ b, #L < κ → ∀ a, L ⊆ Iio a → P a L → a < b := by
    intro L
    by_cases hL : #L < κ
    · have h1 : #{a | L ⊆ Iio a ∧ P a L} ≤ T := by
        by_contra h2
        exact hcon L hL (card_eq_of_not_le hW h2)
      obtain ⟨b, hb⟩ := bounded hT hW _ h1
      exact ⟨b, fun _ a h1 h2 => hb a ⟨h1, h2⟩⟩
    · obtain ⟨b, -⟩ := bounded hT hW ∅ (by simp)
      exact ⟨b, fun h => absurd h hL⟩
  choose b hb using hb
  have hg : ∀ x : W, ∃ y, x < y ∧ ∀ L ⊆ Iio x, #L < κ → b L < y := by
    intro x
    have h1 : #(insert x (b '' {L : Set W | L ⊆ Iio x ∧ #L < κ}) : Set W) ≤ T := by
      refine mk_insert_le.trans (Cardinal.add_le_of_le hT ?_ (one_le_aleph0.trans hT))
      exact mk_image_le.trans (card_small_subsets hκ.aleph0_le hκT hpow hW x)
    obtain ⟨y, hy⟩ := bounded hT hW _ h1
    exact ⟨y, hy x (mem_insert _ _), fun L h1 h2 =>
      hy _ (mem_insert_of_mem _ ⟨L, ⟨h1, h2⟩, rfl⟩)⟩
  choose g hg1 hg2 using hg
  obtain ⟨e, he⟩ : ∃ e : W → W, ∀ i, ∀ j < i, g (e j) < e i := by
    have hbd : ∀ (i : W) (ih : ∀ j, j < i → W), ∃ y, ∀ j, ∀ hj : j < i, g (ih j hj) < y := by
      intro i ih
      have h1 : #(Set.range fun j : Iio i => g (ih j.1 j.2)) ≤ T :=
        mk_range_le.trans (mk_Iio_le hW i)
      obtain ⟨y, hy⟩ := bounded hT hW _ h1
      exact ⟨y, fun j hj => hy _ ⟨⟨j, hj⟩, rfl⟩⟩
    choose F hF using hbd
    let e : W → W := (wellFounded_lt (α := W)).fix F
    refine ⟨e, fun i j hj => ?_⟩
    have h1 : e i = F i (fun j _ => e j) := (wellFounded_lt (α := W)).fix_eq F i
    rw [h1]
    exact hF i (fun j _ => e j) j hj
  -- the `κ`-th element
  have hκW : κ.ord < typeLT W := by
    rw [hW]; exact ord_lt_ord.2 (lt_succ_iff.2 hκT)
  obtain ⟨i₀, hi₀⟩ := exists_Iio_type hκW
  have hcard0 : #(Iio i₀) = κ := by
    rw [← card_type, hi₀, card_ord]
  have hcardlt : ∀ j < i₀, #(Iic j) < κ := by
    intro j hj
    have h1 := type_Iio_lt_Iio hj
    rw [hi₀, lt_ord, card_type] at h1
    rw [← Iio_insert]
    refine mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le h1 ?_)
    exact one_lt_aleph0.trans_le hκ.aleph0_le
  have hbdd : ∀ J : Set W, J ⊆ Iio i₀ → #J < κ → ∃ j < i₀, ∀ x ∈ J, x < j := by
    intro J hJ hJc
    by_contra h1
    push Not at h1
    have h2 : Iio i₀ ⊆ ⋃ x : J, Iic (x : W) := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := h1 y hy
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxy⟩
    have h3 : #(⋃ x : J, Iic (x : W)) < κ :=
      (card_iUnion_lt_iff_forall_of_isRegular hκ hJc).2 fun x => hcardlt x (hJ x.2)
    exact absurd (hcard0.symm.le.trans (mk_le_mk_of_subset h2)) h3.not_ge
  -- the closure point
  have hne : {x : W | ∀ j < i₀, e j < x}.Nonempty := by
    obtain ⟨y, hy⟩ := bounded hT hW (e '' Iio i₀) (mk_image_le.trans (mk_Iio_le hW i₀))
    exact ⟨y, fun j hj => hy _ ⟨j, hj, rfl⟩⟩
  let c := (wellFounded_lt (α := W)).min _ hne
  have hc1 : ∀ j < i₀, e j < c := (wellFounded_lt (α := W)).min_mem _ hne
  have hc2 : ∀ y < c, ∃ j < i₀, y ≤ e j := by
    intro y hy
    by_contra h1
    push Not at h1
    exact (wellFounded_lt (α := W)).not_lt_min _ (show y ∈ {x : W | ∀ j < i₀, e j < x} from h1) hy
  obtain ⟨L, hL1, hL2, hL3⟩ := h c
  have h1 : ∀ y : L, ∃ j < i₀, (y : W) ≤ e j := fun y => hc2 y (hL1 y.2)
  choose j hj1 hj2 using h1
  obtain ⟨j', hj', hj''⟩ := hbdd (Set.range j) (by rintro _ ⟨y, rfl⟩; exact hj1 y)
    (mk_range_le.trans_lt hL2)
  obtain ⟨j₂, hj₂, hj₂'⟩ := hbdd {j'} (by simpa using hj')
    (by simpa using one_lt_aleph0.trans_le hκ.aleph0_le)
  have h2 : L ⊆ Iio (e j') := by
    intro y hy
    calc y ≤ e (j ⟨y, hy⟩) := hj2 ⟨y, hy⟩
      _ < g (e (j ⟨y, hy⟩)) := hg1 _
      _ < e j' := he _ _ (hj'' _ ⟨⟨y, hy⟩, rfl⟩)
  have h3 : b L < c := ((hg2 _ L h2 hL2).trans (he _ _ (hj₂' j' rfl))).trans (hc1 _ hj₂)
  exact absurd (hb L hL2 c hL1 hL3) h3.not_gt

end

end T1172
