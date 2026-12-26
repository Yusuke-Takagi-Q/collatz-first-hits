import Separate
/-! The overlap of two distinct rays has a contracting asymptotic oscillation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

namespace Ray

def Osc (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ m≥N, ∀ n≥N, |u m-u n| ≤ L+ε

theorem Osc.mono {u : ℕ → ℝ} {a b : ℝ} (h : Osc u a) (hab : a≤b) : Osc u b := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun m hm n hn => (hN m hm n hn).trans (by linarith)⟩

theorem osc_of_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    Osc u 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε he
  exact ⟨N,fun m hm n hn => by simpa [Real.dist_eq] using (hN m hm n hn).le⟩

theorem initial {B : ℝ} (hb : 0<B) (h : Single B) (s t : Ray) :
    Osc (joint s t) (B*s.w*t.w) := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (pair_bound hb h s t ε he)
  refine ⟨N,fun m hm n hn => ?_⟩
  apply abs_le.mpr
  constructor <;> linarith only [hN m hm,hN n hn,pair_nonneg s t m,pair_nonneg s t n]

theorem combine (s t : Ray) {a b : ℝ}
    (h0 : Osc (joint (s.child 0) (t.child 0)) a)
    (h1 : Osc (joint (s.child 1) (t.child 1)) b) :
    Osc (joint s t) (Q*(a+b)) := by
  intro ε he
  obtain ⟨M,hM⟩ := h0 (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := h1 (ε/2) (by positivity)
  refine ⟨M+N+s.j+t.j+3,?_⟩
  rintro (_|m) hm (_|n) hn <;> try omega
  rw [joint_step _ _ m (by omega) (by omega),joint_step _ _ n (by omega) (by omega),
      ← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos ordQ_pos]
  have h := add_le_add (hM m (by omega) n (by omega)) (hN m (by omega) n (by omega))
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans h) ordQ_pos.le).trans ?_
  linarith only [mul_lt_mul_of_pos_right qlt he]

def Good (L : ℝ) := ∀ s t : Ray, Osc (joint s t) (L*s.w*t.w)

theorem merge (s t : Ray) {L A B C : ℝ} (hl : 0≤L)
    (h0 : Osc (joint (s.child 0) (t.child 0)) (A*L*(s.child 0).w*(t.child 0).w))
    (h1 : Osc (joint (s.child 1) (t.child 1)) (B*L*(s.child 1).w*(t.child 1).w))
    (he : Q*(A*r^(s.bit 0)*r^(t.bit 0)+B*r^(s.bit 1)*r^(t.bit 1)) ≤ C) :
    Osc (joint s t) (C*L*s.w*t.w) := by
  apply (combine s t h0 h1).mono
  simp only [wstep]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg hl s.wp.le) t.wp.le)]

theorem flip {L : ℝ} (hl : 0≤L) (h : Good L) (s t : Ray)
    (hne : s.bit 0 ≠ t.bit 0) :
    Osc (joint s t) (9/10*L*s.w*t.w) := by
  apply merge s t (A:=1) (B:=1) hl
  · simpa using h (s.child 0) (t.child 0)
  · simpa using h (s.child 1) (t.child 1)
  rcases bits s with ⟨a,b⟩|⟨a,b⟩ <;> rcases bits t with ⟨c,d⟩|⟨c,d⟩ <;>
    first | omega | simpa [a,b,c,d] using pair_cost

theorem same_bits {s t : Ray} (he : s.bit 0=t.bit 0) :
    ∀ i : ℤ, i=0 ∨ i=1 → s.bit i = t.bit i := by
  rintro i (rfl|rfl)
  · exact he
  rcases bits s with ⟨a,b⟩|⟨a,b⟩ <;> rcases bits t with ⟨c,d⟩|⟨c,d⟩ <;> omega

theorem budget (x y z : ℝ) (s t : Ray) (he : s.bit 0=t.bit 0)
    (h0 : Q*x+P*y≤z) (h1 : P*x+Q*y≤z) :
    Q*(x*r^(s.bit 0)*r^(t.bit 0)+y*r^(s.bit 1)*r^(t.bit 1)) ≤ z := by
  rw [← he,← same_bits he 1 (.inr rfl)]
  rcases bits s with ⟨a,b⟩|⟨a,b⟩
  · simp only [a,b,pow_zero,pow_one,mul_one]
    linarith only [h0,congrArg (fun u => y*u) qr]
  · simp only [a,b,pow_zero,pow_one,mul_one]
    linarith only [h1,congrArg (fun u => x*u) qr]

theorem forced {L : ℝ} (hl : 0≤L) (h : Good L) (d : ℕ) (s t : Ray)
    (hd : Separated s t d) :
    Osc (joint s t) (9/10*L*s.w*t.w) := by
  induction d generalizing s t with
  | zero => exact False.elim (hd 0 (by simp))
  | succ d ih =>
    by_cases he : s.bit 0=t.bit 0
    · apply merge s t (A:=9/10) (B:=9/10) hl
      · exact ih _ _ (shrink he fun z => hd _)
      · exact ih _ _ (shrink (same_bits he 1 (.inr rfl)) fun z => hd _)
      apply budget _ _ _ s t he <;> linarith [ord_add]
    exact flip hl h s t he

theorem improve {B L : ℝ} (hb : Single B) (hl : 0≤L) (h : Good L) :
    Good (99/100*L) := by
  intro s t
  by_cases eq : s=t
  · subst t
    have ht : joint s s = s.size := by funext n; simp [joint,size]
    rw [ht]
    exact (osc_of_limit (hb s)).mono (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hl) s.wp.le) s.wp.le)
  by_cases he : s.bit 0=t.bit 0
  · obtain ⟨d,hd|hd⟩ := escaping_child eq (same_bits he)
    · apply merge s t (A:=9/10) (B:=1) hl (forced hl h d _ _ hd)
      · simpa using h (s.child 1) (t.child 1)
      apply budget _ _ _ s t he <;> linarith [ord_add,ordQ_range.1,ordQ_range.2]
    · refine merge s t (A:=1) (B:=9/10) hl ?_ (forced hl h d _ _ hd) ?_
      · simpa using h (s.child 0) (t.child 0)
      apply budget _ _ _ s t he <;> linarith [ord_add,ordQ_range.1,ordQ_range.2]
  exact (flip hl h s t he).mono (by
    linarith only [mul_nonneg (mul_nonneg hl s.wp.le) t.wp.le])

theorem joint_limit (s t : Ray) : ∃ a : ℝ, Tendsto (joint s t) atTop (𝓝 a) := by
  obtain ⟨B,hB,h⟩ := singles
  have hg (i : ℕ) : Good ((99/100:ℝ)^i*B) := by
    induction i with
    | zero => rw [pow_zero,one_mul];exact initial hB h
    | succ i ih => rw [pow_succ',mul_assoc];exact improve h (by positivity) ih
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤99/100)
    (by norm_num)).mul_const B).mul_const s.w).mul_const t.w
  simp only [zero_mul] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨N,hN⟩ := hg i s t (ε/2) (half_pos he)
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  linarith [hN m hm n hn]
