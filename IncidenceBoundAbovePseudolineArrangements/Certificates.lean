/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Polynomial certificates for the second and third multiplicities

All polynomials are scaled by a million. On each subinterval we express a
positive multiple of the polynomial minus a positive constant as a sum of
monomials in the two nonnegative distances to its endpoints.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic

/-- Quotient by the linear factor in the two-point case. -/
def doubleQ (x : ℝ) : ℝ :=
  1387008*x^5 -
  1306368*x^4 -
  648144*x^3 +
  547344*x^2 +
  240660*x +
  1779500

set_option maxHeartbeats 2000000 in
private theorem doubleQ0 (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 0) : 0 < doubleQ x := by
  let u := x + 1
  let v := -x
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht : 1 * (doubleQ x - 1) =
      1779499*u^5 +
      8656835*u^4*v +
      17379694*u^3*v^2 +
      18641206*u^2*v^3 +
      9566807*u*v^4 +
      40951*v^5 := by
    unfold doubleQ u v
    ring
  have hp : 0 ≤ 1 * (doubleQ x - 1) := by rw [ht]; positivity
  linarith

set_option maxHeartbeats 2000000 in
private theorem doubleQ1 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) : 0 < doubleQ x := by
  let u := x
  let v := 1 - x
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht : 1 * (doubleQ x - 1) =
      1999999*u^5 +
      8899511*u^4*v +
      20232838*u^3*v^2 +
      19304974*u^2*v^3 +
      9138155*u*v^4 +
      1779499*v^5 := by
    unfold doubleQ u v
    ring
  have hp : 0 ≤ 1 * (doubleQ x - 1) := by rw [ht]; positivity
  linarith

theorem doubleQ_pos (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) : 0 < doubleQ x := by
  rcases le_total x (0 : ℝ) with h | h
  · exact doubleQ0 x (by linarith) h
  exact doubleQ1 x (by linarith) hr

/-- Endpoint polynomial in the three-point case. -/
def endpoint (x : ℝ) : ℝ :=
  21672*x^12 -
  260064*x^11 +
  1172808*x^10 -
  2192400*x^9 +
  291123*x^8 +
  4517352*x^7 -
  4135068*x^6 -
  2671704*x^5 +
  4041009*x^4 +
  386316*x^3 -
  240092*x^2 +
  6048

set_option maxHeartbeats 2000000 in
private theorem endpoint0 (x : ℝ) (hl : -11/25 ≤ x) (hr : x ≤ -11/50) : 0 < endpoint x := by
  let u := 25*x + 11
  let v := -50*x - 11
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht : 187064908547461032867431640625 * (endpoint x - 1) =
      141434865857718262022712*u^12 +
      1532991891499769263274944*u^11*v +
      8378176323139818574155392*u^10*v^2 +
      25756145900035134203303640*u^9*v^3 +
      48980370257082622201785315*u^8*v^4 +
      61646239308973299725879904*u^7*v^5 +
      53462316807490142624144688*u^6*v^6 +
      32564190930585562026856704*u^5*v^7 +
      13942707101169396410818815*u^4*v^8 +
      4117541954308908160367640*u^3*v^9 +
      799752285302098208074742*u^2*v^10 +
      92047610206154991473944*u*v^11 +
      4760384853988877264487*v^12 := by
    unfold endpoint u v
    ring
  have hp : 0 ≤ 187064908547461032867431640625 * (endpoint x - 1) := by rw [ht]; positivity
  linarith

set_option maxHeartbeats 2000000 in
private theorem endpoint1 (x : ℝ) (hl : -11/50 ≤ x) (hr : x ≤ 0) : 0 < endpoint x := by
  let u := 50*x + 11
  let v := -x
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht : 3138428376721 * (endpoint x - 1) =
      6047*u^12 +
      3628200*u^11*v +
      968703868*u^10*v^2 +
      151252747404*u^9*v^3 +
      15267434344569*u^8*v^4 +
      1038684772068504*u^7*v^5 +
      48059774070945252*u^6*v^6 +
      1483337593609224408*u^5*v^7 +
      28824545792427165363*u^4*v^8 +
      308910962404720621000*u^3*v^9 +
      1359946661202819154608*u^2*v^10 +
      6569059951713995239904*u*v^11 +
      141434865857718262022712*v^12 := by
    unfold endpoint u v
    ring
  have hp : 0 ≤ 3138428376721 * (endpoint x - 1) := by rw [ht]; positivity
  linarith

set_option maxHeartbeats 2000000 in
private theorem endpoint2 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 11/25) : 0 < endpoint x := by
  let u := x
  let v := 11 - 25*x
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have ht : 3138428376721 * (endpoint x - 1) =
      4984953622873091434287*u^12 +
      1662824223007198638796*u^11*v +
      238475054892871212108*u^10*v^2 +
      19076832091627600400*u^9*v^3 +
      924845225990759238*u^8*v^4 +
      28156334797978992*u^7*v^5 +
      608639992535652*u^6*v^6 +
      15270693487896*u^5*v^7 +
      527037449994*u^4*v^8 +
      14037966096*u^3*v^9 +
      220387618*u^2*v^10 +
      1814100*u*v^11 +
      6047*v^12 := by
    unfold endpoint u v
    ring
  have hp : 0 ≤ 3138428376721 * (endpoint x - 1) := by rw [ht]; positivity
  linarith

theorem endpoint_pos (x : ℝ) (hl : -11/25 ≤ x) (hr : x ≤ 11/25) : 0 < endpoint x := by
  rcases le_total x (-11/50 : ℝ) with h | h
  · exact endpoint0 x (by linarith) h
  rcases le_total x (0 : ℝ) with h | h
  · exact endpoint1 x (by linarith) h
  exact endpoint2 x (by linarith) hr


/-- Excess energy with s the squared modulus and t the real part of the cube
of the first power sum for a triple of product one. -/
def cubic (s t : ℝ) : ℝ :=
  21672*s^6 +
  392616*s^5 -
  260064*s^4*t +
  240723*s^4 -
  1845648*s^3*t -
  3367476*s^3 +
  780192*s^2*t^2 +
  4517352*s^2*t +
  4041009*s^2 +
  50400*s*t^2 -
  2671704*s*t -
  240092*s -
  346752*t^3 -
  767592*t^2 +
  386316*t +
  6048

/-- Compare with the chord joining the endpoint values. -/
theorem cubic_pos (x t : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 11/25) (ht : |t| ≤ x^3) :
    0 < cubic (x^2) t := by
  let b := 386316 - 2671704*x^2 + 4517352*x^4 - 1845648*x^6 - 260064*x^8 - 346752*x^6
  let c := 780192*x^4 + 50400*x^2 - 767592 - 346752*t
  obtain ⟨htl, htr⟩ := abs_le.mp ht
  have hc : c ≤ 0 := by
    have h (i : ℕ) : x^i ≤ (11/25 : ℝ)^i := by gcongr
    unfold c
    linarith [h 2, h 3, h 4]
  have hs : 0 ≤ c * (t^2 - (x^3)^2) :=
    mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr (sq_le_sq.mpr (ht.trans (le_abs_self _))))
  rcases le_total 0 b with hb | hb
  · have he : cubic (x^2) t = endpoint (-x) + b*(t - -(x^3)) + c*(t^2 - (x^3)^2) := by
      unfold cubic endpoint b c
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (endpoint_pos _ (by linarith) (by linarith)) (mul_nonneg hb (sub_nonneg.mpr htl))) hs
  · have he : cubic (x^2) t = endpoint x + b*(t - x^3) + c*(t^2 - (x^3)^2) := by
      unfold cubic endpoint b c
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (endpoint_pos _ (by linarith) hx') (mul_nonneg_of_nonpos_of_nonpos hb
        (sub_nonpos.mpr htr))) hs

end IncidenceBoundAbovePseudolineArrangements.Harmonic
