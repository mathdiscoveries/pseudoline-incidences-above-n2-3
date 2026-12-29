/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Connected.PathConnected

/-!
# Examples in homogeneous coordinates

In coordinates [x:z:y] take lines y = ax − q a²z. At q = 1 every vertex
is double. At q = 0 the lines form a pencil. The affine chart z = 1 exhibits
the crossings. For the complement of a line we normalise y − ax + q a²z to 1.
-/

public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Sanity
open Topology Projectivization
open scoped Classical

private abbrev Triple := (ℝ × ℝ) × ℝ
private abbrev Vectors := {v : Triple // v ≠ 0}

private def point (v : Vectors) : Plane := mk' ℝ v

private theorem continuous_point : Continuous point :=
  continuous_quotient_mk' (s := projectivizationSetoid ℝ Triple)

section
variable (q : ℝ)

private def graph (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] Triple where
  toFun u := (u, a * u.1 - q * a^2 * u.2)
  map_add' u v := by ext <;> simp; ring
  map_smul' t u := by ext <;> simp; ring

private theorem graph_inj (a : ℝ) : Function.Injective (graph q a) :=
  fun _ _ h => congrArg Prod.fst h

private def param (a : ℝ) : ParameterCircle → Plane :=
  Projectivization.map (graph q a) (graph_inj q a)

private def line (a : ℝ) : Set Plane := Set.range (param q a)

private theorem mem_line (a : ℝ) (v : Triple) (hv : v ≠ 0) :
    mk ℝ v hv ∈ line q a ↔ v.2 = a * v.1.1 - q * a^2 * v.1.2 := by
  constructor
  · rintro ⟨u, hu⟩
    induction u using Quotient.inductionOn with
    | _ w =>
      change mk ℝ (graph q a w.val) _ = mk ℝ v hv at hu
      obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp hu.symm
      rw [← ht, ← map_smul]
      rfl
  · intro h
    have hn : v.1 ≠ 0 := by
      intro hz
      apply hv
      exact Prod.ext hz (by simp [h, hz])
    refine ⟨mk ℝ v.1 hn, ?_⟩
    change mk ℝ (graph q a v.1) _ = mk ℝ v hv
    exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact Prod.ext rfl h⟩

private def outside (a : ℝ) (u : ℝ × ℝ) : Vectors :=
  ⟨(u, a * u.1 - q * a^2 * u.2 + 1), by
    intro h
    have hu : u = 0 := congrArg Prod.fst h
    simp [hu] at h⟩

private theorem complement (a : ℝ) : (line q a)ᶜ = Set.range (point ∘ outside q a) := by
  ext p
  induction p using Quotient.inductionOn with
  | _ v =>
    change mk ℝ v.val v.property ∉ line q a ↔ _
    rw [mem_line q]
    constructor
    · intro h
      let d := v.val.2 - (a * v.val.1.1 - q * a^2 * v.val.1.2)
      have hd : d ≠ 0 := sub_ne_zero.mpr h
      refine ⟨(v.val.1.1 / d, v.val.1.2 / d), Eq.symm ?_⟩
      apply (mk_eq_mk_iff' ℝ _ _ _ _).mpr
      refine ⟨d, ?_⟩
      ext <;> simp <;> field_simp
      dsimp [d]
      ring
    · rintro ⟨u, hu⟩ h
      have he := (mem_line q a v.val v.property).mpr h
      change (point ∘ outside q a) u = mk ℝ v.val v.property at hu
      rw [← hu] at he
      have hm := (mem_line q a (outside q a u).val (outside q a u).property).mp he
      simp [outside] at hm

private theorem line_isPseudoline (a : ℝ) : IsPseudoline (line q a) := by
  refine ⟨⟨param q a, ?_, Projectivization.map_injective (graph q a) (graph_inj q a), rfl⟩, ?_⟩
  · apply (isQuotientMap_quotient_mk' (s := projectivizationSetoid ℝ (ℝ × ℝ))).continuous_iff.mpr
    let f : {v : ℝ × ℝ // v ≠ 0} → Vectors :=
      fun v => ⟨graph q a v.val, (map_zero (graph q a)) ▸ (graph_inj q a).ne v.property⟩
    change Continuous (point ∘ f)
    apply continuous_point.comp
    unfold f
    apply Continuous.subtype_mk
    change Continuous (fun v : {v : ℝ × ℝ // v ≠ 0} =>
      (v.val, a * v.val.1 - q * a^2 * v.val.2))
    fun_prop
  · rw [complement q]
    apply isConnected_range
    apply continuous_point.comp
    unfold outside
    fun_prop

end

private def affine (u : ℝ × ℝ) : Plane :=
  mk ℝ ((u.1, 1), u.2) (by simp)

private theorem affine_open : IsOpenEmbedding affine := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · let g : ℝ × ℝ → Vectors := fun u => ⟨((u.1, 1), u.2), by simp⟩
    exact continuous_point.comp (show Continuous g by unfold g; fun_prop)
  · intro u v h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hc
    exact Prod.ext (by simpa [hc.1.2] using hc.1.1.symm) (by simpa [hc.1.2] using hc.2.symm)
  · intro U hU
    let D : Set Vectors := {v | v.val.1.2 ≠ 0}
    let f : Vectors → ℝ × ℝ := fun v => (v.val.1.1 / v.val.1.2, v.val.2 / v.val.1.2)
    have ho : IsOpen D := isOpen_ne_fun (by fun_prop) continuous_const
    have hf : ContinuousOn f D := by
      apply ContinuousOn.prodMk
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ h => h)
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ h => h)
    change IsOpen (point ⁻¹' (affine '' U))
    suffices point ⁻¹' (affine '' U) = D ∩ f ⁻¹' U by
      rw [this]
      exact hf.isOpen_inter_preimage ho hU
    ext v
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp he.symm
      have hn : c ≠ 0 := fun h => v.property (by rw [← hc, h, zero_smul])
      change v.val.1.2 ≠ 0 ∧ (v.val.1.1 / v.val.1.2, v.val.2 / v.val.1.2) ∈ U
      simpa [← hc, hn] using hu
    · rintro ⟨h, hu⟩
      have hn : v.val.1.2 ≠ 0 := h
      refine ⟨f v, hu, Eq.symm ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨v.val.1.2, ?_⟩)⟩
      ext <;> simp [f] <;> field_simp

section
variable (q : ℝ)

/-- Use the two line directions as local coordinate vectors. -/
private def axes (a b : ℝ) (h : a ≠ b) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun u := (q*(a+b)+u.1+u.2, q*(a*b)+a*u.1+b*u.2)
  invFun p := ((p.2 - b*p.1 + q*b^2) / (a-b), (a*p.1 - q*a^2 - p.2) / (a-b))
  left_inv u := by
    have hn := sub_ne_zero.mpr h
    ext <;> dsimp <;> field_simp <;> ring
  right_inv u := by
    have hn := sub_ne_zero.mpr h
    ext <;> dsimp <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def vertex (a b : ℝ) := affine (q*(a+b), q*(a*b))

private theorem affine_mem (u : ℝ × ℝ) (c : ℝ) :
    affine u ∈ line q c ↔ u.2 = c * u.1 - q * c^2 * 1 :=
  mem_line q c ((u.1, 1), u.2) (by simp)

private theorem vertex_mem (a b c : ℝ) : vertex 1 a b ∈ line 1 c ↔ c = a ∨ c = b := by
  rw [vertex, affine_mem, ← sub_eq_zero, ← sub_eq_zero (a := c) (b := a),
    ← sub_eq_zero (a := c) (b := b), ← mul_eq_zero]
  dsimp
  ring_nf

private theorem cross (a b : ℝ) (h : a ≠ b) :
    CrossAt (line q a) (line q b) (vertex q a b) := by
  refine ⟨affine ∘ axes q a b h, affine_open.comp (axes q a b h).isOpenEmbedding,
    by simp [axes, vertex], ?_⟩
  intro u
  change (affine (q*(a+b)+u.1+u.2, q*(a*b)+a*u.1+b*u.2) ∈ line q a ↔ u.2 = 0) ∧
    (affine (q*(a+b)+u.1+u.2, q*(a*b)+a*u.1+b*u.2) ∈ line q b ↔ u.1 = 0)
  rw [affine_mem q, affine_mem q]
  dsimp
  constructor
  · constructor
    · intro he
      apply (mul_eq_zero.mp (show (b-a)*u.2 = 0 by linear_combination he)).resolve_left
      exact sub_ne_zero.mpr h.symm
    · intro he
      rw [he]; ring
  · constructor
    · intro he
      apply (mul_eq_zero.mp (show (a-b)*u.1 = 0 by linear_combination he)).resolve_left
      exact sub_ne_zero.mpr h
    · intro he
      rw [he]; ring

private theorem intersection (a b : ℝ) (h : a ≠ b) :
    line q a ∩ line q b = {vertex q a b} := by
  ext p
  constructor
  · induction p using Quotient.inductionOn with
    | _ v =>
      change mk ℝ v.val v.property ∈ line q a ∧ mk ℝ v.val v.property ∈ line q b →
        mk ℝ v.val v.property = vertex q a b
      rw [mem_line q, mem_line q]
      rintro ⟨ha, hb⟩
      have hx : v.val.1.1 = (q*(a+b))*v.val.1.2 := by
        have hh : (a-b)*(v.val.1.1 - (q*(a+b))*v.val.1.2) = 0 := by linear_combination hb - ha
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h))
      have hy : v.val.2 = q*(a*b)*v.val.1.2 := by rw [ha, hx]; ring
      unfold vertex affine
      apply (mk_eq_mk_iff' ℝ _ _ _ _).mpr
      exact ⟨v.val.1.2, by ext <;> simp [hx, hy, mul_comm]⟩
  · rintro rfl
    simp only [vertex, Set.mem_inter_iff, affine_mem]
    constructor <;> ring

private theorem line_inj : Function.Injective (line q) := by
  intro a b he
  let p : Plane := mk ℝ (((1 : ℝ), (0 : ℝ)), a) (by simp)
  have h (c : ℝ) : p ∈ line q c ↔ a = c := by
    exact (mem_line q c ((1, 0), a) (by simp)).trans (by simp)
  exact (h b).mp (he ▸ (h a).mpr rfl)

end

private def slope {n : ℕ} (i : Fin n) : ℝ := i.val

private theorem slope_inj {n : ℕ} : Function.Injective (@slope n) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- A finite list of vertices can always be supplied from the pairwise intersection
condition, even if several pairs give the same point. -/
theorem vertex_enumeration {n : ℕ} (L : Fin n → Set Plane)
    (meet : ∀ i j, i ≠ j → ∃ p, L i ∩ L j = {p} ∧ CrossAt (L i) (L j) p) :
    ∃ V : Finset Plane, ∀ p, p ∈ V ↔ ∃ i j, i ≠ j ∧ p ∈ L i ∧ p ∈ L j := by
  let P := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let f : P → Plane := fun ij => (meet _ _ ij.property).choose
  have hf (ij : P) : L ij.val.1 ∩ L ij.val.2 = {f ij} :=
    (meet _ _ ij.property).choose_spec.1
  refine ⟨Finset.univ.image f, fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨_, _, ij.property, ?_⟩
    change f ij ∈ L ij.val.1 ∩ L ij.val.2
    rw [hf]
    exact Set.mem_singleton _
  · rintro ⟨i,j,h,hi,hj⟩
    let ij : P := ⟨(i,j), h⟩
    have hp : p ∈ L ij.val.1 ∩ L ij.val.2 := ⟨hi,hj⟩
    rw [hf, Set.mem_singleton_iff] at hp
    exact Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, hp.symm⟩

private def family (q : ℝ) (n : ℕ) (hn : 1 ≤ n) : PseudolineArrangement n :=
  let L : Fin n → Set Plane := fun i => line q (slope i)
  have meet : ∀ i j, i ≠ j → ∃ p, L i ∩ L j = {p} ∧ CrossAt (L i) (L j) p :=
    fun _ _ h => ⟨_, intersection q _ _ (slope_inj.ne h), cross q _ _ (slope_inj.ne h)⟩
  ⟨hn, L, (line_inj q).comp slope_inj, fun _ => line_isPseudoline q _, meet,
    (vertex_enumeration L meet).choose, (vertex_enumeration L meet).choose_spec⟩

private theorem double {n : ℕ} (hn : 1 ≤ n) (p : Plane) (hp : p ∈ (family 1 n hn).vertices) :
    (family 1 n hn).mult p = 2 := by
  obtain ⟨i, j, h, hi, hj⟩ := ((family 1 n hn).mem_vertices p).mp hp
  have he : p ∈ line 1 (slope i) ∩ line 1 (slope j) := ⟨hi, hj⟩
  rw [intersection 1 _ _ (slope_inj.ne h), Set.mem_singleton_iff] at he
  subst p
  unfold PseudolineArrangement.mult
  rw [← Finset.card_pair h]
  congr 1
  ext k
  change k ∈ Finset.univ.filter (fun k : Fin n =>
    vertex 1 (slope i) (slope j) ∈ line 1 (slope k)) ↔ _
  simp [vertex_mem, slope_inj.eq_iff]

theorem parameter_nonempty : Nonempty ParameterCircle :=
  ⟨mk ℝ (1, (0 : ℝ)) (by simp)⟩

theorem parameter_not_subsingleton : ¬ Subsingleton ParameterCircle := by
  intro h
  have he := @Subsingleton.elim ParameterCircle h (mk ℝ ((1 : ℝ), (0 : ℝ)) (by simp))
    (mk ℝ ((0 : ℝ), (1 : ℝ)) (by simp))
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp he
  simp at ht

theorem plane_nonempty : Nonempty Plane := ⟨affine (0,0)⟩

theorem plane_not_subsingleton : ¬ Subsingleton Plane := by
  intro h
  have he := affine_open.injective (h.elim (affine (0,0)) (affine (0,1)))
  simp at he

theorem pseudoline_exists : ∃ L : Set Plane, IsPseudoline L := ⟨_, line_isPseudoline 1 0⟩

theorem empty_not_pseudoline : ¬ IsPseudoline ∅ := by
  rintro ⟨⟨f, _, _, he⟩, _⟩
  obtain ⟨u⟩ := parameter_nonempty
  exact Set.notMem_empty (f u) (he ▸ Set.mem_range_self u)

theorem crossing_exists :
    ∃ L M : Set Plane, ∃ p, IsPseudoline L ∧ IsPseudoline M ∧ CrossAt L M p :=
  ⟨_, _, _, line_isPseudoline 1 0, line_isPseudoline 1 1, cross 1 0 1 zero_ne_one⟩

theorem no_self_crossing (L : Set Plane) (p : Plane) : ¬ CrossAt L L p := by
  rintro ⟨f, _, _, hf⟩
  have h := hf (1,0)
  exact one_ne_zero (h.2.mp (h.1.mpr rfl))

theorem arrangement_exists (n : ℕ) (hn : 1 ≤ n) : Nonempty (PseudolineArrangement n) :=
  ⟨family 1 n hn⟩

/-- A concrete domain for the two counting identities and averaging. -/
theorem incidence_counts_nonvacuous : ∃ (n : ℕ) (_A : PseudolineArrangement n), True :=
  ⟨3, family 1 3 (by decide), trivial⟩

theorem no_zero_arrangement : ¬ Nonempty (PseudolineArrangement 0) :=
  fun ⟨A⟩ => Nat.not_succ_le_zero 0 A.positive

theorem cap_witness (n : ℕ) (hn : 400 ≤ n) :
    ∃ A : PseudolineArrangement n, ∀ p ∈ A.vertices, (A.mult p : ℝ) ≤ (n : ℝ) / 200 := by
  have h : 1 ≤ n := by omega
  refine ⟨family 1 n h, fun p hp => ?_⟩
  rw [double h p hp]
  have hn' : (400 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem multiplicity_witness :
    ∃ A : PseudolineArrangement 2, ∃ p ∈ A.vertices, A.mult p = 2 := by
  let A := family 1 2 (by decide)
  obtain ⟨p, h, _⟩ := A.meet 0 1 zero_ne_one
  have hi : p ∈ A.line 0 ∩ A.line 1 := h.symm ▸ Set.mem_singleton p
  have hp := (A.mem_vertices p).mpr ⟨0, 1, zero_ne_one, hi.1, hi.2⟩
  exact ⟨A, p, hp, double A.positive p hp⟩

theorem epsilon_witness : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∃ A : PseudolineArrangement 2, ∃ p ∈ A.vertices, ε * 2 ≤ (A.mult p : ℝ) := by
  obtain ⟨A,p,hp,he⟩ := multiplicity_witness
  exact ⟨1/2, by norm_num, by norm_num, A,p,hp,by rw [he]; norm_num⟩

theorem multiplicity_not_always_one :
    ¬ ∀ (A : PseudolineArrangement 2) (p : Plane), p ∈ A.vertices → A.mult p = 1 := by
  obtain ⟨A, p, hp, h⟩ := multiplicity_witness
  intro hall
  exact (by decide : (2 : ℕ) ≠ 1) (h.symm.trans (hall A p hp))

theorem one_line_witness :
    ∃ A : PseudolineArrangement 1, ∀ i, A.verticesOn i = ∅ := by
  refine ⟨family 1 1 le_rfl, fun i => ?_⟩
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨i, j, h, _⟩ := ((family 1 1 le_rfl).mem_vertices p).mp (Finset.mem_filter.mp hp).1
  exact h (Subsingleton.elim i j)

/-- Pencils witness the degree hypothesis of the contrapositive at arbitrarily large sizes. -/
theorem low_degree_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : PseudolineArrangement n, ∀ i, (A.verticesOn i).card ≤ ⌈(n : ℝ) / 3⌉₊ := by
  let A := family 0 n hn
  refine ⟨A, fun i => ?_⟩
  have hs : A.verticesOn i ⊆ {affine (0,0)} := by
    intro p hp
    obtain ⟨j,k,h,hj,hk⟩ := (A.mem_vertices p).mp (Finset.mem_filter.mp hp).1
    have he : p ∈ line 0 (slope j) ∩ line 0 (slope k) := ⟨hj,hk⟩
    rw [intersection 0 _ _ (slope_inj.ne h), Set.mem_singleton_iff] at he
    simpa [vertex] using he
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_singleton]
  exact Nat.ceil_pos.mpr (by positivity)

theorem verticesOn_not_always_empty :
    ¬ ∀ (A : PseudolineArrangement 2) (i : Fin 2), A.verticesOn i = ∅ := by
  obtain ⟨A, p, hp, _⟩ := multiplicity_witness
  obtain ⟨i, j, _, hi, _⟩ := (A.mem_vertices p).mp hp
  intro h
  have hm : p ∈ A.verticesOn i := Finset.mem_filter.mpr ⟨hp, hi⟩
  simp [h] at hm

end IncidenceBoundAbovePseudolineArrangements.Sanity
