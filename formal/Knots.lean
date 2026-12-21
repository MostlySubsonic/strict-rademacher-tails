import formal.Projection
namespace HP
open Pilot
noncomputable section

/-- The binary recursion uses the very same remaining signs at every row.
Lower thresholds may be loose, but every sign pattern must be covered. -/
inductive LowRows : List ℝ → ℝ → List ℝ → Prop where
  | done {d t : ℝ} (h : t ≤ -d) : LowRows [] d [t]
  | fork {a d : ℝ} {as l r : List ℝ} (p : LowRows as d l)
      (m : LowRows as (d-2*a) r) : LowRows (a::as) d (l++r)

def atRows (ts : List ℝ) (x : ℝ) := (ts.map (fun t => win t x)).sum

theorem lowRows_le {as ts : List ℝ} {d : ℝ} (h : LowRows as d ts) (x : ℝ) :
    rows as d x ≤ atRows ts x := by
  induction h with
  | done e =>
    simp only [rows,atRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    apply win_le; linarith
  | fork _ _ i j =>
    rw [rows, atRows,List.map_append,List.sum_append]
    exact add_le_add i j

theorem price_sum (xs ts : List ℝ) (p : ℝ → ℝ)
    (hp : ∀ t ∈ ts, avg xs (win t) 0 ≤ p t) :
    avg xs (atRows ts) 0 ≤ (ts.map p).sum := by
  induction ts with
  | nil => exact (avg_constant xs 0 0).le
  | cons a ts ih =>
    have he : atRows (a::ts) = fun x => win a x + atRows ts x := by
      funext; simp [atRows]
    rw [he,avg_add,List.map_cons,List.sum_cons]
    exact add_le_add (hp _ (List.mem_cons_self ..))
      (ih (fun t ht => hp _ (List.mem_cons_of_mem _ ht)))

theorem scalar_rows (as xs ts : List ℝ) (t c : ℝ) (p : ℝ → ℝ)
    (h : LowRows as (as.sum-t) ts)
    (hp : ∀ x ∈ ts, avg xs (win x) 0 ≤ p x) (budget : (ts.map p).sum ≤ 2^as.length*c) :
    avg (as++xs) (win t) 0 ≤ c := by
  have e := (avg_mono xs _ _ (lowRows_le h) 0).trans ((price_sum xs ts p hp).trans budget)
  rw [rows_avg,sub_sub_cancel] at e
  exact le_of_mul_le_mul_left e (by positivity)

/-- For x>0 select the largest nonnegative threshold strictly below x,
or zero. Equality with x is deliberately excluded. -/
def knot (ts : List ℝ) (y : ℝ) := y=0 ∨ (0 ≤ y ∧ y ∈ ts)
theorem preceding (ts : List ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ y, knot ts y ∧ 0 ≤ y ∧ y < x ∧ ∀ t ∈ ts, t < x → t ≤ y := by
  induction ts with
  | nil => exact ⟨0, Or.inl rfl, le_rfl, hx, by simp⟩
  | cons a ts ih =>
    obtain ⟨y,hy,yn,yx,h⟩ := ih
    by_cases b : y < a ∧ a < x
    · have an := yn.trans b.1.le
      refine ⟨a,Or.inr ⟨an,List.mem_cons_self ..⟩,an,b.2,?_⟩
      intro t ht tx
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le_rfl
      · exact (h t ht tx).trans b.1.le
    · refine ⟨y,?_,yn,yx,?_⟩
      · exact hy.imp_right (fun p => ⟨p.1,List.mem_cons_of_mem _ p.2⟩)
      · intro t ht tx
        rcases List.mem_cons.mp ht with rfl|ht
        · exact le_of_not_gt (fun e => b ⟨e,tx⟩)
        · exact h _ ht tx

/-- The first half-line is open in x. Its right limit is closed in y.
The reflected half-line drops at equality and remains open. -/
def afterRows (ts : List ℝ) (y : ℝ) :=
  (ts.map (fun t => ((if t ≤ y then 1 else 0) + win t (-y)))).sum

theorem knot_le (ts : List ℝ) {x y : ℝ} (h : y < x)
    (left : ∀ t ∈ ts, t < x → t ≤ y) :
    double (atRows ts) x ≤ afterRows ts y := by
  induction ts with
  | nil => simp [atRows,double,afterRows]
  | cons a ts ih =>
    have step := ih (fun t ht => left t (List.mem_cons_of_mem _ ht))
    have q : win a (-x) ≤ win a (-y) := win_le (by linarith)
    have p : win a x ≤ (if a ≤ y then (1:ℝ) else 0) := by
      by_cases ha : a < x
      · simp [win,ha,left a (List.mem_cons_self ..) ha]
      · simp only [win,if_neg ha];split <;> norm_num
    simp only [double,atRows,afterRows,List.map_cons,List.sum_cons] at step ⊢
    linarith only [step,q,p]

theorem knot_envelope (as ts : List ℝ) (d : ℝ) (g : ℝ → ℝ)
    (h : LowRows as d ts) (zero : double (atRows ts) 0 ≤ g 0)
    (prices : ∀ y, knot ts y → ∀ x, y < x → afterRows ts y ≤ g x) :
    ∀ x, 0 ≤ x → double (rows as d) x ≤ g x := by
  intro x hx
  refine (add_le_add (lowRows_le h x) (lowRows_le h (-x))).trans ?_
  rcases hx.eq_or_lt with e|p
  · subst x; exact zero
  · obtain ⟨y,hy,_,yx,hit⟩ := preceding ts p
    exact (knot_le ts yx hit).trans (prices y hy x yx)

def rightStairs : List Step → ℝ → ℝ
  | [], _ => 0
  | s::ss, y => (if s.knot ≤ y then s.height else 0) + rightStairs ss y

theorem step_right (ss : List Step) {x y : ℝ} (h : y < x)
    (ok : ∀ s ∈ ss, 0 ≤ s.height) : rightStairs ss y ≤ stairs ss x := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    rw [rightStairs,stairs]
    apply add_le_add _ (ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)))
    have hs := ok _ (List.mem_cons_self ..)
    split
    next b =>
      rw [both,win,if_pos (lt_of_le_of_lt b h)]
      linarith only [mul_nonneg hs (win_nonneg s.knot (-x))]
    · exact mul_nonneg hs (add_nonneg (win_nonneg _ _) (win_nonneg _ _))

theorem finite_staircase (as xs ts : List ℝ) (t c b : ℝ) (ss : List Step)
    (h : LowRows as (as.sum-t) ts)
    (zero : double (atRows ts) 0 ≤ b + stairs ss 0)
    (knots : ∀ y, knot ts y → afterRows ts y ≤ b + rightStairs ss y)
    (valid : ∀ s ∈ ss, 0 ≤ s.height ∧ avg xs (win s.knot) 0 ≤ s.price)
    (budget : b + charge ss ≤ 2*2^as.length*c) :
    avg (as++xs) (win t) 0 ≤ c := by
  apply conditional _ _ _ _ _ _ _ valid budget
  apply knot_envelope as ts _ _ h zero
  intro y hy x yx
  exact (knots y hy).trans (add_le_add le_rfl (step_right ss yx (fun z hz => (valid z hz).1)))

theorem finite_moment (as xs ts : List ℝ) (t c u s : ℝ) (n : ℕ)
    (h : LowRows as (as.sum-t) ts)
    (hs : 0 ≤ s) (hu : energy xs ≤ u)
    (zero : double (atRows ts) 0 ≤ (2*2^as.length*c - s*(oddFactor n * u^n)) + s*0^(2*n))
    (knots : ∀ y, knot ts y → afterRows ts y ≤
      (2*2^as.length*c - s*(oddFactor n * u^n)) + s*y^(2*n)) :
    avg (as++xs) (win t) 0 ≤ c := by
  apply moment_rows as xs t c u s n hs hu
  apply knot_envelope as ts _ _ h zero
  intro y hy x yx
  have yn : 0 ≤ y := hy.elim (fun e => e.ge) (fun e => e.1)
  exact (knots y hy).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn yx.le _) hs))

end
end HP
