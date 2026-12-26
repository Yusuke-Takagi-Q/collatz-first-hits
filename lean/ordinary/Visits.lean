import ClockLimit

/-! Ordinary Collatz first visits. No hypothesis of global termination. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP


def C (y : ℤ) := if y%2=0 then y/2 else 3*y+1
def first (n : ℕ) (y : ℤ) : Prop := C^[n] y=1 ∧ ∀ i<n, C^[i] y ≠ 1
def ball (n : ℕ) (y : ℤ) : Prop := ∃ i≤n, C^[i] y=1

theorem ball_pos {n : ℕ} {y : ℤ} (h : ball n y) : 0<y := by
  obtain ⟨i,hi,e⟩ := h
  clear hi
  induction i generalizing y with
  | zero => simp at e; omega
  | succ i ih =>
    rw [iterate_succ_apply] at e
    have := ih e
    unfold C at this; split at this <;> omega

theorem first_zero (y : ℤ) : first 0 y ↔ y=1 := by simp [first]
theorem first_step (n : ℕ) (y : ℤ) : first (n+1) y ↔ y≠1 ∧ first n (C y) := by
  unfold first
  rw [iterate_succ_apply]
  constructor
  · exact fun ⟨h,e⟩ => ⟨e 0 (by omega),h,fun j hj => by
      rw [← iterate_succ_apply];exact e (j+1) (by omega)⟩
  · rintro ⟨hy,h,e⟩
    refine ⟨h,?_⟩
    rintro (_|j) hj
    · exact hy
    rw [iterate_succ_apply]
    exact e _ (by omega)

theorem ball_step (n : ℕ) (y : ℤ) : ball (n+1) y ↔ y=1 ∨ ball n (C y) := by
  constructor
  · rintro ⟨_|j,h,e⟩
    · exact Or.inl e
    rw [iterate_succ_apply] at e
    exact .inr ⟨j,by omega,e⟩
  · rintro (rfl|⟨j,h,e⟩)
    · exact ⟨0,by omega,rfl⟩
    exact ⟨j+1,by omega,by rw [iterate_succ_apply,e]⟩

theorem ball_clock (k : ℕ) (y : ℤ) (hk : 1≤k) :
    ball (k + if Even y then 1 else 2) y ↔ ball k (T y) := by
  by_cases he : Even y
  · have hv := Int.even_iff.mp he
    simp [he,ball_step,C,T,hv,show y≠1 by omega]
  · have hv := mt Int.even_iff.mpr he
    have hm : (3*y+1)%2=0 := by omega
    have hn : 3*y+1≠1 := by omega
    simp only [he,ite_false,ball_step,C,hv,hm,hn,ite_true,false_or,T]
    exact or_iff_right_of_imp (by
      intro hy; subst y
      exact ⟨1,hk,by decide⟩)

theorem first_one (y : ℤ) : first 1 y ↔ y=2 := by
  rw [first_step 0,first_zero]
  unfold C; split <;> omega

theorem first_two (y : ℤ) : first 2 y ↔ y=4 := by
  rw [first_step 1,first_one]
  unfold C; split <;> omega

theorem first_even (k : ℕ) (z : ℤ) : first (k+1) (2*z) ↔ first k z := by
  rw [first_step]
  simp [C,show 2*z≠1 by omega]

theorem first_odd (k : ℕ) (z : ℤ) :
    first (k+2) (2*z+1) ↔ z≠0 ∧ first k (3*z+2) := by
  rw [first_step,show C (2*z+1)=2*(3*z+2) by unfold C; split <;> omega,first_even]
  rw [show 2*z+1≠1 ↔ z≠0 by omega]

theorem layer_even (k : ℕ) (z : ℤ) : layer (k+1) 4 (2*z) ↔ layer k 4 z := by
  constructor
  · rintro ⟨_|h,he⟩
    · have := he.2; simp [cost,oddCount] at this
    exact ⟨h,(ce h k 4 z).mp he⟩
  · rintro ⟨h,he⟩; exact ⟨h+1,(ce h k 4 z).mpr he⟩

theorem layer_odd (k : ℕ) (z : ℤ) : layer (k+2) 4 (2*z+1) ↔ layer k 4 (3*z+2) := by
  constructor
  · rintro ⟨_|h,he⟩
    · have := he.2; simp [cost,oddCount] at this
    exact ⟨h,(co h k 4 z).mp he⟩
  · rintro ⟨h,he⟩; exact ⟨h+1,(co h k 4 z).mpr he⟩

theorem first_eq (k : ℕ) (y : ℤ) : first (k+2) y ↔ layer k 4 y := by
  induction k using Nat.twoStepInduction generalizing y with
  | zero => rw [first_two,zero_layer]
  | one =>
    rw [first_step 2,first_two,by_root 0]
    simp only [zero_layer,Nat.zero_ne_add_one,false_and,exists_false,and_false,or_false]
    unfold C; split <;> omega
  | more k ih ih' =>
    obtain ⟨z,rfl|rfl⟩ : ∃ z, y=2*z ∨ y=2*z+1 := ⟨y/2,by omega⟩
    · rw [first_even,layer_even,ih']
    · rw [first_odd,layer_odd,← ih]
      exact and_iff_right_of_imp (by
        intro h hz
        subst z
        exact h.2 1 (by omega) (by decide))

theorem first_fin (n : ℕ) : {y | first n y}.Finite := by
  rcases n with _|_|n
  · simp [first_zero]
  · simp [first_one]
  · simpa only [first_eq] using layer_fin n 4

theorem ball_union (n : ℕ) (y : ℤ) : ball (n+1) y ↔ ball n y ∨ first (n+1) y := by
  constructor
  · rintro ⟨j,h,e⟩
    by_cases he : ball n y
    · exact .inl he
    have hn : ∀ i≤n, C^[i] y≠1 := fun i hi hi' => he ⟨i,hi,hi'⟩
    have ht : j=n+1 := by by_contra hj;exact hn j (by omega) e
    exact .inr ⟨ht ▸ e,fun i hi => hn i (by omega)⟩
  · rintro (⟨j,h,e⟩|⟨e,_⟩)
    · exact ⟨j,by omega,e⟩
    exact ⟨n+1,le_rfl,e⟩

theorem ball_fin (n : ℕ) : {y | ball n y}.Finite := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    exact (ih.union (first_fin (n+1))).subset (fun y h => (ball_union n y).mp h)

def rows (n : ℕ) (S : ℤ → Prop) := Q^n * cnt (fun y => first n y ∧ S y)
def balls (n : ℕ) (S : ℤ → Prop) := Q^n * cnt (fun y => ball n y ∧ S y)

theorem rows_eq (k : ℕ) (S : ℤ → Prop) : rows (k+2) S = Q^2 * mass k 4 S := by
  unfold rows mass
  rw [pow_add,mul_comm (Q^k),mul_assoc]
  simp only [first_eq]

theorem ball_lim (S : ℤ → Prop) {v : ℝ} (h : Tendsto (fun n => rows n S) atTop (𝓝 v)) :
    Tendsto (fun n => balls n S) atTop (𝓝 (v/P)) := by
  have hp := ordP_pos
  apply contract (r:=Q) (by rw [abs_of_pos ordQ_pos]; exact qlt)
  rw [show v/P - Q*(v/P)=v by field_simp;linear_combination -v*ord_add]
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  change rows (n+1) S = balls (n+1) S - Q * balls n S
  have he : (fun y => ball (n+1) y ∧ S y) =
      fun y => (ball n y ∧ S y) ∨ (first (n+1) y ∧ S y) := by
    funext y; simp only [ball_union,or_and_right]
  have hd : ∀ y, (ball n y ∧ S y) → (first (n+1) y ∧ S y) → False := by
    rintro y ⟨⟨j,hj,e⟩,_⟩ ⟨hh,_⟩
    exact hh.2 j (by omega) e
  unfold balls rows
  rw [he,cnt_sum ((ball_fin _).subset (fun _ h => h.1))
    ((first_fin _).subset (fun _ h => h.1)) hd,pow_succ]
  ring

theorem odd_rows (n : ℕ) : rows (n+1) (fun y => Odd y) =
    rows (n+1) allZ - Q * rows n allZ := by
  have he : cnt (fun y => first (n+1) y ∧ Odd y) = cnt (fun z => first (n+1) (2*z+1)) := by
    symm
    apply cnt_map (fun z => 2*z+1) (by intro a b h; dsimp at h; omega)
    · intro z; exact and_iff_left ⟨z,rfl⟩
    · rintro y ⟨_,z,h⟩; exact ⟨z,h.symm⟩
  simp only [rows,allZ,and_true,he]
  rw [cnt_evenOdd (first_fin (n+1))]
  simp only [first_even,pow_succ]; ring

theorem ordinary_limits : ∃ v : ℝ, 0<v ∧
    Tendsto (fun n => rows n allZ) atTop (𝓝 v) ∧
    Tendsto (fun n => rows n (fun y => Odd y)) atTop (𝓝 (P*v)) ∧
    Tendsto (fun n => balls n allZ) atTop (𝓝 (v/P)) ∧
    ∀ d a, Tendsto (fun n => balls n (res d a)) atTop (𝓝 ((v/P)/3^d)) := by
  obtain ⟨s,hs,h⟩ := root_limit
  let v := Q^2*s
  have hq := ordQ_pos
  have f : Tendsto (fun n => rows n allZ) atTop (𝓝 v) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa only [rows_eq,Z] using h.const_mul (Q^2)
  refine ⟨v,by unfold v; positivity,f,?_,ball_lim _ f,?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hl := (f.comp (tendsto_add_atTop_nat 1)).sub (f.const_mul Q)
    rw [show v-Q*v=P*v by linear_combination -v*ord_add] at hl
    simpa only [odd_rows,Function.comp_def] using hl
  · intro d a
    rw [show v/P/3^d=v/3^d/P by ring]
    apply ball_lim
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa only [rows_eq,v,mul_div_assoc] using (class_limit h d a).const_mul (Q^2)
