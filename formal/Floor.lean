import formal.Integer
namespace HP
open Pilot
noncomputable section

def floors (N : ℕ) (a : List ℝ) := a.map (fun x => ⌊(N:ℝ)*x⌋₊)

theorem floorSorted (N : ℕ) {a : List ℝ} (ha : Sorted a) :
    (floors N a).Pairwise (· ≥ ·) :=
  List.pairwise_map.mpr (ha.1.imp fun hij =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left hij (Nat.cast_nonneg N)))

theorem floorSum (N : ℕ) (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    ((floors N a).sum:ℝ) ≤ N * a.sum := by
  induction a with
  | nil => simp [floors]
  | cons x a ih =>
    have hx := ha x (by simp)
    have h := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons,mul_add]
    change ((⌊(N:ℝ)*x⌋₊ + (floors N a).sum : ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx)) h

theorem floorEnergy (N : ℕ) (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    (normSq (floors N a):ℝ) ≤ (N:ℝ)^2 * energy a := by
  induction a with
  | nil => simp [floors,normSq,energy]
  | cons x a ih =>
    have hx := ha x (by simp)
    have h := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    change (normSq (⌊(N:ℝ)*x⌋₊::floors N a):ℝ) ≤ _
    rw [normSq,Nat.cast_add,Nat.cast_pow,energy,mul_add,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx)) _) h

/-- One positive slack simultaneously protects every winning choice in the entire tree.
No assumption on ties or on the sizes of gaps for losing choices. -/
theorem floorWins (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (t x : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (y : ℝ),
      N*x - y + a.length < N*η →
      avg a (win t) x ≤ avg (liftNat (floors N a)) (win (N*t)) y := by
  induction a generalizing x with
  | nil =>
    by_cases hx : t < x
    · refine ⟨x-t, sub_pos.mpr hx, ?_⟩
      intro N y h
      simp only [List.length_nil,Nat.cast_zero] at h
      have hy : (N:ℝ)*t < y := by linarith
      simp [avg,win,hx,hy,floors,liftNat]
    · refine ⟨1, zero_lt_one, ?_⟩
      intro N y _
      simp only [floors,liftNat,List.map_nil,avg,win,if_neg hx]
      split <;> norm_num
  | cons b a ih =>
    have hb := ha b (by simp)
    have hp : ∀ y ∈ a, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    obtain ⟨u,hu,pu⟩ := ih hp (x+b)
    obtain ⟨v,hv,pv⟩ := ih hp (x-b)
    refine ⟨min u v,lt_min hu hv,?_⟩
    intro N y h
    rw [List.length_cons,Nat.cast_succ] at h
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
    have hu' := h.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hN)
    have hv' := h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hN)
    change _ ≤ avg ((⌊(N:ℝ)*b⌋₊:ℝ) :: liftNat (floors N a)) _ _
    rw [avg,avg]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add
    · apply pu
      linarith only [hu',Nat.lt_floor_add_one ((N:ℝ)*b)]
    · apply pv
      linarith only [hv',Nat.floor_le (mul_nonneg hN hb)]

theorem level_le (N k : ℕ) (a : List ℝ) (ha : Sorted a) (he : energy a = 1)
    (hs : (a.take (k+1)).sum < Real.sqrt k) :
    level k (normSq (floors N a)) (cutoff k (floors N a)) ≤ N*Real.sqrt k := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  apply max_le
  · rw [cutoff,floors,← List.map_take]
    exact (floorSum N _ (fun x h => ha.2 _ (List.mem_of_mem_take h))).trans
      (mul_le_mul_of_nonneg_left hs.le hN)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hN (Real.sqrt_nonneg _),?_⟩
    have h := floorEnergy N a ha.2
    rw [he,mul_one] at h
    rw [Nat.cast_mul,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem below_of_test {k r d : ℕ} (hd : 0 < d) (h : Test k r d) :
    Below k ((r:ℝ)/d) := by
  intro a ha he hl hs _
  obtain ⟨η,hη,hp⟩ := floorWins a ha.2 (Real.sqrt k) 0
  obtain ⟨N,hN⟩ := exists_nat_gt ((a.length:ℝ)/η)
  have h0 := hp N 0 (by simpa using (div_lt_iff₀ hη).mp hN)
  have l : k+1 < (floors N a).length := by simpa [floors] using hl
  have q := (pass_iff k r d hd _).mp (h _ (floorSorted N ha) l)
  apply h0.trans
  apply le_trans _ q
  exact avg_mono _ _ _ (fun x => win_le (sub_le_sub_left (level_le N k a ha he hs) x)) _

theorem arithmetic_equivalence :
    Conjecture61 ↔ Test 2 1 8 ∧ Test 3 1 16 ∧ Test 4 9 256 := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := exact_iff.mp h
    refine ⟨test_of_upper (by decide) (by decide) ?_,
            test_of_upper (by decide) (by decide) ?_,
            test_of_upper (by decide) (by decide) ?_⟩
    · norm_num; exact a
    · norm_num; exact b
    · have h4 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
      norm_num [h4]; exact c
  · rintro ⟨a,b,c⟩
    have u := below_of_test (by decide) a
    have v := below_of_test (by decide) b
    have w := below_of_test (by decide) c
    norm_num at u v w
    exact reduction.mpr ⟨u,v,w⟩

end
end HP
