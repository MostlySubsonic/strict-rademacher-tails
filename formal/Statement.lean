import formal.Bridge

/-! The event is counted on the full cube with exactly 2^n equally likely vertices.
Each coordinate is a Bool, true for +1 and false for -1. -/
namespace HP
open Pilot
noncomputable section

def score {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  ∑ i, if e i then a i else -a i

def tail {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun e : Fin n → Bool => t < score a e)).card : ℝ) / 2^n

def values (t : ℝ) : Set ℝ :=
  {p | ∃ (n : ℕ) (a : Fin n → ℝ), (∑ i, a i ^ 2) = 1 ∧ tail a t = p}

def F (t : ℝ) : ℝ := sSup (values t)

def Conjecture61 : Prop :=
  F (Real.sqrt 2) = 1/8 ∧ F (Real.sqrt 3) = 1/16 ∧ F 2 = 9/256

def Upper (t c : ℝ) : Prop :=
  ∀ xs : List ℝ, energy xs = 1 → avg xs (win t) 0 ≤ c

def splitIndex (n : ℕ) : Fin (n+1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by cases i <;> simp

def splitCube (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun e := (e 0, fun i => e i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv e := by funext i; induction i using Fin.cases <;> simp
  right_inv p := by ext <;> simp

theorem sumSucc {n : ℕ} (g : Fin (n+1) → ℝ) :
    ∑ i, g i = g 0 + ∑ i : Fin n, g i.succ := by
  rw [Fintype.sum_equiv (splitIndex n) g (fun i => g ((splitIndex n).symm i))
         (fun i => by simp), Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

theorem energyVec {n : ℕ} (a : Fin n → ℝ) : energy (List.ofFn a) = ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [energy]
  | succ n ih => rw [List.ofFn_succ, energy, ih, sumSucc]

theorem cube {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ∑ e, f (x + score a e) = 2^n * avg (List.ofFn a) f x := by
  induction n generalizing x with
  | zero => simp [score, avg, Fintype.sum_unique]
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    let G (p : Bool × (Fin n → Bool)) := f ((if p.1 then x+a 0 else x-a 0) + score b p.2)
    have eq (e : Fin (n+1) → Bool) : f (x + score a e) = G (splitCube n e) := by
      simp only [score, sumSucc, G, splitCube, Equiv.coe_fn_mk, b]
      cases h : e 0 <;> simp [h, sub_eq_add_neg, add_assoc]
    rw [Fintype.sum_equiv (splitCube n) _ G eq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [G, Bool.false_eq_true, ↓reduceIte, ih, List.ofFn_succ, avg, pow_succ]
    dsimp [b]
    ring

theorem tail_eq {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    tail a t = avg (List.ofFn a) (win t) 0 := by
  have h := cube a (win t) 0
  simp only [zero_add, win, Finset.sum_boole] at h
  unfold tail
  apply (div_eq_iff (by positivity : (2:ℝ)^n ≠ 0)).2
  rw [mul_comm]
  exact h

theorem values_iff {p t : ℝ} :
    p ∈ values t ↔ ∃ xs : List ℝ, energy xs = 1 ∧ avg xs (win t) 0 = p := by
  constructor
  · rintro ⟨n,a,ha,hp⟩
    exact ⟨_, (energyVec a).trans ha, (tail_eq a t).symm.trans hp⟩
  · rintro ⟨xs,ha,hp⟩
    refine ⟨xs.length,xs.get,?_,?_⟩
    · rwa [← energyVec,List.ofFn_get]
    · rwa [tail_eq,List.ofFn_get]

theorem avg_constant (xs : List ℝ) (c x : ℝ) : avg xs (fun _ => c) x = c := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih => rw [avg,ih,ih];ring

theorem prob_le (xs : List ℝ) (t x : ℝ) : avg xs (win t) x ≤ 1 := by
  have h (y : ℝ) : win t y ≤ 1 := by unfold win; split <;> norm_num
  exact (avg_mono xs _ (fun _ => 1) h x).trans_eq (avg_constant xs 1 x)

theorem bounded (t : ℝ) : BddAbove (values t) := by
  refine ⟨1,?_⟩
  intro p hp
  obtain ⟨xs,_,rfl⟩ := values_iff.mp hp
  exact prob_le xs t 0

theorem attain {xs : List ℝ} {t : ℝ} (h : energy xs = 1) :
    avg xs (win t) 0 ≤ F t := le_csSup (bounded t) (values_iff.mpr ⟨xs,h,rfl⟩)

theorem upper_iff (t c : ℝ) : Upper t c ↔ F t ≤ c := by
  constructor
  · intro h
    refine csSup_le ⟨_, values_iff.mpr ⟨[1], by norm_num [energy],rfl⟩⟩ ?_
    intro x hx
    obtain ⟨a,ha,rfl⟩ := values_iff.mp hx
    exact h a ha
  · exact fun h _ ha => le_trans (attain ha) h

theorem antitone : Antitone F := by
  intro t u h
  apply (upper_iff _ _).mp
  intro xs hs
  exact (avg_mono xs (win u) (win t) (fun x => win_le (by linarith)) 0).trans (attain hs)

end
end HP
