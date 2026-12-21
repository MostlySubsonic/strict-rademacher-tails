import formal.Reduce
namespace HP
open Pilot

def normSq : List ℕ → ℕ
  | [] => 0
  | a::as => a^2 + normSq as

/-- The same tail on both branches. Both comparisons are strict. -/
def hits (k q p : ℕ) : List ℕ → ℤ → ℕ
  | [], s => if (p:ℤ) < s ∧ ((k*q : ℕ):ℤ) < s^2 then 1 else 0
  | a::as, s => hits k q p as (s+a) + hits k q p as (s-a)

def cutoff (k : ℕ) (a : List ℕ) : ℕ := (a.take (k+1)).sum

def Pass (k r d : ℕ) (a : List ℕ) : Prop :=
  d * hits k (normSq a) (cutoff k a) a 0 ≤ r * 2^a.length

def Test (k r d : ℕ) : Prop :=
  ∀ a : List ℕ, a.Pairwise (· ≥ ·) → k+1 < a.length → Pass k r d a

noncomputable section

def liftNat (a : List ℕ) : List ℝ := a.map Nat.cast
def level (k q p : ℕ) : ℝ := max p (Real.sqrt ((k*q : ℕ):ℝ))

theorem liftEnergy (a : List ℕ) : energy (liftNat a) = normSq a := by
  induction a with
  | nil => simp [liftNat,energy,normSq]
  | cons x a ih =>
    change (x:ℝ)^2 + energy (liftNat a) = _
    rw [ih,normSq,Nat.cast_add,Nat.cast_pow]

theorem square_iff (k q p : ℕ) (s : ℤ) :
    level k q p < (s:ℝ) ↔ (p:ℤ) < s ∧ ((k*q : ℕ):ℤ) < s^2 := by
  rw [level,max_lt_iff,← Int.cast_lt (R:=ℝ) (m:=(p:ℤ)) (n:=s),
      ← Int.cast_lt (R:=ℝ) (m:=((k*q:ℕ):ℤ)) (n:=s^2),Int.cast_pow,
      Int.cast_natCast,Int.cast_natCast]
  exact and_congr_right fun h => Real.sqrt_lt' ((Nat.cast_nonneg _).trans_lt h)

theorem hits_exact (k q p : ℕ) (a : List ℕ) (s : ℤ) :
    (hits k q p a s:ℝ) = 2^a.length * avg (liftNat a) (win (level k q p)) s := by
  induction a generalizing s with
  | nil =>
    simp only [hits, liftNat, List.map_nil, avg, win, List.length_nil, pow_zero, one_mul,
      square_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  | cons x a ih =>
    rw [hits,Nat.cast_add,ih,ih,List.length_cons,pow_succ,Int.cast_add,Int.cast_sub,
      Int.cast_natCast]
    change _ = _ * avg ((x:ℝ)::liftNat a) _ _
    rw [avg]
    ring

theorem pass_iff (k r d : ℕ) (hd : 0 < d) (a : List ℕ) :
    Pass k r d a ↔ avg (liftNat a) (win (level k (normSq a) (cutoff k a))) 0 ≤ (r:ℝ)/d := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  have h2 : 0 < (2:ℝ)^a.length := pow_pos (by norm_num) _
  rw [Pass,← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,hits_exact,Int.cast_zero,le_div_iff₀ h,
    ← mul_le_mul_iff_of_pos_right (c:=(r:ℝ)) h2]
  ring_nf

theorem test_of_upper {k r d : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (up : Upper (Real.sqrt k) ((r:ℝ)/d)) : Test k r d := by
  intro a _ _
  rw [pass_iff _ _ _ hd]
  have hr : (0:ℝ) ≤ (r:ℝ)/d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hq : normSq a = 0
  · have he := cauchy (liftNat a)
    rw [liftEnergy,hq,Nat.cast_zero,mul_zero] at he
    rw [avgLeSum]
    · exact hr
    · intro b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.cast_nonneg _
    · apply le_trans _ (le_max_right _ _)
      nlinarith [Real.sqrt_nonneg ((k*normSq a:ℕ):ℝ)]
  have h : Real.sqrt ((k*normSq a:ℕ):ℝ) ≤ level k (normSq a) (cutoff k a) :=
    le_max_right _ _
  apply normalize (k:=(k:ℝ)) hr (fun b _ e => up b e)
  · exact lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by omega) (by omega)))) h
  · rw [liftEnergy,← Nat.cast_mul]
    exact (Real.sqrt_le_iff.mp h).2

end
end HP
