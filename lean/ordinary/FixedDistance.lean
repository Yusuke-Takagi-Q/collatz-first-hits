import Adjacency

/-! Positive two-point limits at any fixed distance, with the left endpoint
in a prescribed ternary class. The three-step branch at distance one
can be used repeatedly before the disjoint four-step coalescence. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary.FixedDistance
open Filter Function
open scoped Topology Classical
local notation "Q" => ordQ

def hits (j : ℕ) (a : ℤ) (d n : ℕ) (z : ℤ) : Prop :=
  ball n (3^j*z+a) ∧ ball n (3^j*z+a+d)

def scaled (j : ℕ) (a : ℤ) (d n : ℕ) : ℝ :=
  3^j * Q^n * cnt (hits j a d n)

private theorem finite_hits (j : ℕ) (a : ℤ) (d n : ℕ) : {z | hits j a d n z}.Finite := by
  have hi : Injective (fun z : ℤ => 3^j*z+a) := by
    intro x y h
    exact mul_left_cancel₀ (by positivity : (3:ℤ)^j ≠ 0) (add_right_cancel h)
  exact ((ball_fin n).preimage hi.injOn).subset fun _ h => h.1

private theorem converges (j : ℕ) (a : ℤ) (d : ℕ) :
    ∃ u : ℝ, Tendsto (scaled j a d) atTop (𝓝 u) := by
  obtain ⟨v,hv⟩ := Ray.joint_limit ⟨j,a⟩ ⟨j,a+d⟩
  have hq : Q^j ≠ 0 := pow_ne_zero _ ordQ_pos.ne'
  refine ⟨3^j / Q^j * v, ?_⟩
  apply (((hv.comp (tendsto_add_atTop_nat j)).const_mul ((3:ℝ)^j / Q^j))).congr'
  filter_upwards with n
  simp only [Function.comp_apply,Ray.joint,Ray.live,Ray.val,Ray.slope,Nat.add_sub_cancel_right,
    scaled,pow_add]
  field_simp
  congr 1
  apply cnt_congr
  intro z
  unfold hits
  rw [add_comm a,add_comm (a+(d:ℤ)),add_assoc]

def mass (j : ℕ) (a : ℤ) (d : ℕ) : ℝ := (converges j a d).choose

theorem limit (j : ℕ) (a : ℤ) (d : ℕ) :
    Tendsto (scaled j a d) atTop (𝓝 (mass j a d)) := (converges j a d).choose_spec

theorem nonneg (j : ℕ) (a : ℤ) (d : ℕ) : 0 ≤ mass j a d := by
  apply ge_of_tendsto (limit j a d)
  filter_upwards with n
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ordQ_pos.le _)) (cnt_nonneg _)

private theorem singles : ∃ B : ℝ, 0 < B ∧ ∀ j a, mass j a 0 = B := by
  obtain ⟨v,hv,_,_,_,hs⟩ := ordinary_limits
  have hp := ordP_pos
  refine ⟨v/ordP,by positivity,fun j a => ?_⟩
  have h := (hs j a).const_mul ((3:ℝ)^j)
  rw [mul_div_cancel₀ _ (by positivity : (3:ℝ)^j ≠ 0)] at h
  apply tendsto_nhds_unique (limit j a 0)
  apply h.congr'
  filter_upwards with n
  simp only [scaled,balls,← mul_assoc]
  congr 1
  symm
  apply cnt_map (fun z : ℤ => 3^j*z+a)
  · intro x y e
    exact mul_left_cancel₀ (by positivity : (3:ℤ)^j ≠ 0) (add_right_cancel e)
  · intro z
    simp [hits,res]
  · rintro y ⟨_,z,hz⟩
    exact ⟨z,by omega⟩

/-- Any prescribed low binary digits are possible inside a ternary class. -/
private theorem lift_bits (j : ℕ) (a : ℤ) (h : ℕ) (c : ℤ) :
    ∃ t b : ℤ, ∀ z : ℤ, 3^j*(2^h*z+t)+a = 2^h*(3^j*z+b)+c := by
  obtain ⟨b,hb⟩ := res_translate h j c a
  obtain ⟨t,ht⟩ := (hb c).mpr (by simp [res])
  refine ⟨t,b,fun z => ?_⟩
  rw [mul_add, ← ht]
  ring

private theorem one (z : ℤ) (n : ℕ) (h : ball n (3*z+1)) : ball (n+3) (4*z+1) := by
  apply (ball_step _ _).mpr; right
  rw [show C (4*z+1) = 12*z+4 by unfold C; split <;> omega]
  apply (ball_step _ _).mpr; right
  rw [show C (12*z+4) = 6*z+2 by unfold C; split <;> omega]
  apply (ball_step _ _).mpr; right
  rw [show C (6*z+2) = 3*z+1 by unfold C; split <;> omega]; exact h

private theorem two (z : ℤ) (n : ℕ) (h : ball n (3*z+2)) : ball (n+3) (4*z+2) := by
  apply (ball_step _ _).mpr; right
  rw [show C (4*z+2) = 2*z+1 by unfold C; split <;> omega]
  apply (ball_step _ _).mpr; right
  rw [show C (2*z+1) = 6*z+4 by unfold C; split <;> omega]
  apply (ball_step _ _).mpr; right
  rw [show C (6*z+4) = 3*z+2 by unfold C; split <;> omega]; exact h

private theorem twice (z : ℤ) (n : ℕ) (h : ball n z) : ball (n+1) (2*z) := by
  apply (ball_step _ _).mpr; right
  rw [show C (2*z) = z by unfold C; split <;> omega]; exact h


/-- A single affine restriction, with r extra ternary digits. -/
private theorem restrict_mass {j d r e k : ℕ} {a b : ℤ}
    (f : ℤ → ℤ) (hi : Injective f)
    (hf : ∀ n z, hits (j+r) b e n z → hits j a d (n+k) (f z)) :
    Q^k / 3^r * mass (j+r) b e ≤ mass j a d := by
  apply le_of_tendsto_of_tendsto ((limit (j+r) b e).const_mul (Q^k / 3^r))
    ((limit j a d).comp (tendsto_add_atTop_nat k))
  filter_upwards with n
  have sub : f '' {z | hits (j+r) b e n z} ⊆ {z | hits j a d (n+k) z} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hf n z hz
  have hu := Set.ncard_le_ncard sub (finite_hits ..)
  rw [Set.ncard_image_of_injective _ hi] at hu
  have hn : cnt (hits (j+r) b e n) ≤ cnt (hits j a d (n+k)) := Nat.cast_le.mpr hu
  have hq := ordQ_pos
  change Q^k / 3^r * scaled (j+r) b e n ≤ scaled j a d (n+k)
  unfold scaled
  calc
    _ = (3:ℝ)^j * Q^(n+k) * cnt (hits (j+r) b e n) := by
      rw [pow_add,pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

private theorem even_step (j : ℕ) (a : ℤ) (d : ℕ) :
    ∃ b : ℤ, Q * mass j b d ≤ mass j a (2*d) := by
  obtain ⟨t,b,h⟩ := lift_bits j a 1 0
  simp only [pow_one,add_zero] at h
  refine ⟨b, ?_⟩
  suffices Q^1/3^0 * mass (j+0) b d ≤ mass j a (2*d) by simpa using this
  apply restrict_mass (fun z => 2*z+t) (by intro x y e; dsimp at e; omega)
  intro n z hz
  unfold hits at *
  rw [h z]
  refine ⟨twice _ _ hz.1, ?_⟩
  rw [show 2*(3^j*z+b)+((2*d:ℕ):ℤ) = 2*(3^j*z+b+d) by omega]
  exact twice _ _ hz.2

private theorem odd_one (j : ℕ) (a : ℤ) (d : ℕ) :
    ∃ b t : ℤ, (∀ z : ℤ, 3^j*(4*z+t)+a = 4*(3^j*z+b)+1) ∧
      ∀ n z, hits (j+1) (3*b+1) (3*d+1) n z →
        hits j a (4*d+1) (n+3) (4*z+t) := by
  obtain ⟨t,b,h⟩ := lift_bits j a 2 1
  norm_num at h
  refine ⟨b,t,h,fun n z hz => ?_⟩
  unfold hits at *
  rw [h z]
  rw [show (3:ℤ)^(j+1)*z+(3*b+1) = 3*(3^j*z+b)+1 by ring] at hz
  refine ⟨one _ _ hz.1, ?_⟩
  rw [show 4*(3^j*z+b)+1+((4*d+1:ℕ):ℤ) = 4*(3^j*z+b+d)+2 by omega]
  apply two
  convert hz.2 using 1
  omega

private theorem odd_three (j : ℕ) (a : ℤ) (d : ℕ) :
    ∃ b : ℤ, Q^3/3 * mass (j+1) b (3*d+2) ≤ mass j a (4*d+3) := by
  obtain ⟨t,b,h⟩ := lift_bits j a 2 2
  norm_num at h
  refine ⟨3*b+2, ?_⟩
  rw [← pow_one (3:ℝ)]
  apply restrict_mass (fun z => 4*z+t) (by intro x y e; dsimp at e; omega)
  intro n z hz
  unfold hits at *
  rw [h z]
  rw [show (3:ℤ)^(j+1)*z+(3*b+2) = 3*(3^j*z+b)+2 by ring] at hz
  refine ⟨two _ _ hz.1, ?_⟩
  rw [show 4*(3^j*z+b)+2+((4*d+3:ℕ):ℤ) = 4*(3^j*z+b+d+1)+1 by omega]
  apply one
  convert hz.2 using 1
  omega


/-- At distance one the 4 mod 8 branch coalesces. The disjoint 1 mod 4
branch leaves the distance unchanged and costs three steps. -/
private theorem renew (j : ℕ) (a : ℤ) :
    ∃ b c : ℤ, Q^4/3 * mass (j+1) b 0 + Q^3/3 * mass (j+1) c 1 ≤ mass j a 1 := by
  obtain ⟨s,b,h⟩ := lift_bits j a 3 4
  norm_num at h
  obtain ⟨c,t,g,step⟩ := odd_one j a 0
  norm_num at step
  refine ⟨3*b+2,3*c+1,?_⟩
  have tr := (limit (j+1) (3*c+1) 1).comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto_of_tendsto
    (((limit (j+1) (3*b+2) 0).const_mul (Q^4/3)).add (tr.const_mul (Q^3/3)))
    ((limit j a 1).comp (tendsto_add_atTop_nat 4))
  filter_upwards with n
  let S := {z | hits (j+1) (3*b+2) 0 n z}
  let T := {z | hits (j+1) (3*c+1) 1 (n+1) z}
  let f := fun z : ℤ => 8*z+s
  let g' := fun z : ℤ => 4*z+t
  have hf : Injective f := by intro x y e; unfold f at e; omega
  have hg : Injective g' := by intro x y e; unfold g' at e; omega
  have hd : Disjoint (f '' S) (g' '' T) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    unfold f g' at he
    have bad := g y
    rw [he,h x] at bad
    omega
  have sub : (f '' S) ∪ (g' '' T) ⊆ {z | hits j a 1 (n+4) z} := by
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · change hits j a 1 (n+4) (8*x+s)
      unfold hits
      rw [h x,Nat.cast_one]
      apply four_steps
      rw [show 3*(3^j*x+b)+2 = (3:ℤ)^(j+1)*x+(3*b+2) by ring]
      exact hx.1
    · exact step (n+1) x hx
  have hc := Set.ncard_le_ncard sub (finite_hits ..)
  rw [Set.ncard_union_eq hd ((finite_hits ..).image f) ((finite_hits ..).image g'),
      Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg] at hc
  have hu : cnt (hits (j+1) (3*b+2) 0 n) + cnt (hits (j+1) (3*c+1) 1 (n+1))
      ≤ cnt (hits j a 1 (n+4)) := by
    unfold cnt
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hc
  have hq := ordQ_pos
  have hv := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (3:ℝ)^j * Q^(n+4))
  change Q^4/3 * scaled (j+1) (3*b+2) 0 n +
    Q^3/3 * scaled (j+1) (3*c+1) 1 (n+1) ≤ scaled j a 1 (n+4)
  unfold scaled
  convert hv using 1
  ring

private theorem fixed_point : Q^4/3 + Q^3/3 * (Q^2/4) = Q^2/4 := by
  have e : Q^2 + 3*Q = 3 := by linarith [pq,ord_add]
  linear_combination (Q^2*(Q+1)/12) * e

private theorem adjacent {B : ℝ} (hzero : ∀ j a, mass j a 0 = B)
    (j : ℕ) (a : ℤ) : Q^2/4 * B ≤ mass j a 1 := by
  let r := Q^3/3
  have hq := ordQ_pos
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by
    have h : Q^3 ≤ 1 := pow_le_one₀ hq.le qlt.le
    unfold r
    linarith
  have h (i j : ℕ) (a : ℤ) : (1-r^i)*(Q^2/4 * B) ≤ mass j a 1 := by
    induction i generalizing j a with
    | zero => simpa using nonneg j a 1
    | succ i ih =>
      obtain ⟨b,c,he⟩ := renew j a
      rw [hzero] at he
      refine le_trans ?_ he
      calc
        _ = Q^4/3 * B + r*((1-r^i)*(Q^2/4 * B)) := by
          rw [pow_succ]
          unfold r
          linear_combination -B * fixed_point
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _ _) hr)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
  rw [sub_zero] at ht
  simpa only [one_mul] using le_of_tendsto (ht.mul_const (Q^2/4 * B))
    (Eventually.of_forall (fun i => h i j a))


/-- A positive lower bound depending on the distance only. The count has
already been multiplied by 3^j to compensate for the ternary restriction. -/
theorem uniform_lower (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ j a, c ≤ mass j a d := by
  have hq := ordQ_pos
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst d
      obtain ⟨B,hB,hzero⟩ := singles
      exact ⟨Q^2/4 * B,by positivity,adjacent hzero⟩
    by_cases h2 : d % 2 = 0
    · obtain ⟨c,hc,h⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨Q*c,by positivity,fun j a => ?_⟩
      obtain ⟨b,hb⟩ := even_step j a (d/2)
      rw [show 2*(d/2)=d by omega] at hb
      exact le_trans (mul_le_mul_of_nonneg_left (h j b) hq.le) hb
    by_cases h4 : d % 4 = 1
    · obtain ⟨c,hc,h⟩ := ih (3*(d/4)+1) (by omega) (by omega)
      refine ⟨Q^3/3*c,by positivity,fun j a => ?_⟩
      obtain ⟨b,t,_,ht⟩ := odd_one j a (d/4)
      have hs := restrict_mass (fun z => 4*z+t) (by intro x y e; dsimp at e; omega) ht
      rw [pow_one, show 4*(d/4)+1=d by omega] at hs
      exact le_trans (mul_le_mul_of_nonneg_left (h _ _) (by positivity)) hs
    · obtain ⟨c,hc,h⟩ := ih (3*(d/4)+2) (by omega) (by omega)
      refine ⟨Q^3/3*c,by positivity,fun j a => ?_⟩
      obtain ⟨b,hb⟩ := odd_three j a (d/4)
      rw [show 4*(d/4)+3=d by omega] at hb
      exact le_trans (mul_le_mul_of_nonneg_left (h _ _) (by positivity)) hb

private theorem ratio (d : ℕ) :
    Tendsto (fun n => cnt (fun x => ball n x ∧ ball n (x+d)) / cnt (ball n))
      atTop (𝓝 (mass 0 0 d / mass 0 0 0)) := by
  obtain ⟨B,hB,hzero⟩ := singles
  have hq := ordQ_pos
  apply ((limit 0 0 d).div (limit 0 0 0) (by rw [hzero]; exact hB.ne')).congr'
  filter_upwards with n
  have he (k : ℕ) : scaled 0 0 k n =
      Q^n * cnt (fun x => ball n x ∧ ball n (x+k)) := by
    unfold scaled
    rw [pow_zero,one_mul]
    congr 1
    apply cnt_congr
    intro x
    simp [hits]
  rw [Pi.div_apply, he d,he 0,mul_div_mul_left _ _ (pow_ne_zero _ hq.ne')]
  simp

/-- For every positive integer d the proportion of starts whose translate
by d also hits the target by the same deadline has a positive limit. -/
theorem positive_pair_limit (d : ℕ) (hd : 0 < d) :
    ∃ m : ℝ, 0 < m ∧ Tendsto
      (fun n => cnt (fun x => ball n x ∧ ball n (x+d)) / cnt (ball n)) atTop (𝓝 m) := by
  obtain ⟨B,hB,hzero⟩ := singles
  obtain ⟨c,hc,hc'⟩ := uniform_lower d hd
  exact ⟨_,div_pos (hc.trans_le (hc' 0 0)) (by rw [hzero]; exact hB),ratio d⟩

theorem adjacent_lower {m : ℝ}
    (hm : Tendsto (fun n => cnt (adj n) / cnt (ball n)) atTop (𝓝 m)) :
    Q^2/4 ≤ m := by
  obtain ⟨B,hB,hzero⟩ := singles
  have ht := ratio 1
  simp only [Nat.cast_one,hzero] at ht
  unfold adj at hm
  rw [tendsto_nhds_unique hm ht]
  exact (le_div_iff₀ hB).mpr (adjacent hzero 0 0)

#print axioms Ordinary.FixedDistance.uniform_lower
#print axioms Ordinary.FixedDistance.positive_pair_limit
#print axioms Ordinary.FixedDistance.adjacent_lower
end Ordinary.FixedDistance
