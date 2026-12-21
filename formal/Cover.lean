import formal.Scaled
namespace HP
open Pilot
noncomputable section

def StripZone (a : List ℝ) (k : ℕ) : Prop :=
  ∃ h xs, a = h ++ xs ∧ h.length = k ∧ Easy h xs (Real.sqrt k-h.sum)

def DeepZone (a : List ℝ) (k : ℕ) : Prop :=
  ∃ b h xs, a = (b::h) ++ xs ∧ (b::h).length = k+4 ∧
    2*Real.sqrt (energy xs) ≤ (b::h).sum-Real.sqrt k-2*b

structure Candidate (k : ℕ) (c : ℝ) (a : List ℝ) : Prop where
  sorted : Sorted a
  norm : energy a = 1
  long : k+1 < a.length
  top : (a.take (k+1)).sum < Real.sqrt k
  shorter : ∀ b : List ℝ, b.length < a.length → ScaleBound k c b
  outside : ¬ StripZone a k
  shallow : k = 3 ∨ k = 4 → ¬ DeepZone a k

theorem residual (k : ℕ) (c : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 4)
    (min : 1 ≤ 2^(k+1)*c)
    (min' : k = 3 ∨ k = 4 → (k+5:ℝ) ≤ 2^(k+4)*c)
    (needed : ∀ a : List ℝ, Candidate k c a → avg a (win (Real.sqrt k)) 0 ≤ c) :
    Below k c := by
  intro a ho he hl hs ih
  have e : (k:ℝ)*energy a ≤ (Real.sqrt k)^2 := by
    rw [he,mul_one,Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases hz : StripZone a k
  · obtain ⟨h,xs,rfl,rfl,hw⟩ := hz
    have u := stripScaled h xs _ hk' (fun y hy => ho.2 _ (List.mem_append_left _ hy)) e hw
    exact le_of_mul_le_mul_left (u.trans min) (by positivity)
  by_cases hd : (k=3 ∨ k=4) ∧ DeepZone a k
  · obtain ⟨h34,b,h,xs,rfl,len,hr⟩ := hd
    obtain ⟨big,so,_⟩ := List.pairwise_append.mp ho.1
    have ha : ∀ x ∈ h, 0 ≤ x := fun x hx =>
      ho.2 x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
    have hxs : Sorted xs := ⟨so,fun x hx => ho.2 x (List.mem_append_right _ hx)⟩
    have kt : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hm : ((b::h).length = 7 ∧ (k:ℝ)=3) ∨ ((b::h).length = 8 ∧ (k:ℝ)=4) := by
      rcases h34 with rfl|rfl <;> norm_num at len ⊢ <;> exact len
    have u := deep b h xs ha hxs k _ (Real.sqrt_pos.mpr kt)
      (List.pairwise_cons.mp big).1 hm e hr
    have v := min' h34
    rw [len,Nat.cast_add,Nat.cast_ofNat] at u
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(k+4) by positivity)
    linarith only [u,v]
  exact needed _ ⟨ho,he,hl,hs,ih,hz,fun w h => hd ⟨w,h⟩⟩

/-- Analytic leaf conditions. Each constructor requires actual proofs.
An external verifier's return code cannot instantiate either constructor. -/
inductive Leaf (t c : ℝ) (a : List ℝ) : Prop where
  | harmonic (r : ℝ) (terms : List (ℝ × (ℝ → ℝ)))
      (hr : 0 ≤ r) (hs : 48 ≤ r^2) (funEq : Harmonics terms)
      (pos : ∀ x, 0 ≤ synth terms x)
      (band : ∀ x, t < |x| → |x| ≤ r → 1 ≤ synth terms x)
      (budget : Price a terms + 1/1000000000 ≤ 2*c) : Leaf t c a
  | steps (head xs : List ℝ) (base : ℝ) (ss : List Step)
      (split : a = head ++ xs) (nonempty : head ≠ [])
      (point : ∀ x, 0 ≤ x → double (rows head (head.sum-t)) x ≤ base + stairs ss x)
      (valid : ∀ s ∈ ss, 0 ≤ s.height ∧ avg xs (win s.knot) 0 ≤ s.price)
      (budget : base + charge ss ≤ 2*2^head.length*c) : Leaf t c a

theorem leaf_sound {t c : ℝ} {a : List ℝ} (ht : 0 ≤ t)
    (he : energy a = 1) (h : Leaf t c a) : avg a (win t) 0 ≤ c := by
  cases h with
  | harmonic r terms hr hs funEq pos band budget =>
    exact harmonic_bound _ _ _ _ he ht hr hs terms funEq pos band budget
  | steps head xs base ss split _ point valid budget =>
    rw [split]
    exact conditional _ _ _ _ _ _ point valid budget

/-- Coverage with real endpoints. A count split must include all n+1 children. -/
inductive Tree (k : ℕ) (c cap : ℝ) : Box → ℝ → ℝ → Prop where
  | leaf {b : Box} {v u : ℝ}
      (proof : ∀ a, Candidate k c a → InCell b v u cap a → Leaf (Real.sqrt k) c a) :
      Tree k c cap b v u
  | variance {b : Box} {v u w : ℝ}
      (lo : Tree k c cap b v w) (hi : Tree k c cap b w u) : Tree k c cap b v u
  | bins {p s : Box} {l h t v u : ℝ} {n : ℕ}
      (children : ∀ j ≤ n, Tree k c cap (p ++ block t h j ++ block l t (n-j) ++ s) v u) :
      Tree k c cap (p ++ block l h n ++ s) v u

theorem tree_sound {k : ℕ} {c cap v u : ℝ} {b : Box} (tree : Tree k c cap b v u)
    (a : List ℝ) (cand : Candidate k c a) (cell : InCell b v u cap a) :
    avg a (win (Real.sqrt k)) 0 ≤ c := by
  induction tree with
  | leaf proof => exact leaf_sound (Real.sqrt_nonneg _) cand.norm (proof a cand cell)
  | @variance b v u w _ _ left right =>
    obtain ⟨hd,xs,e,hb,hc,lo,hi⟩ := cell
    rcases le_total (energy xs) w with le|ge
    · exact left ⟨hd,xs,e,hb,hc,lo,le⟩
    · exact right ⟨hd,xs,e,hb,hc,ge,hi⟩
  | @bins p s l h t v u n _ child =>
    obtain ⟨hd,xs,e,hb,hc,lo,hi⟩ := cell
    have ord := cand.sorted.1
    rw [e] at ord
    obtain ⟨j,hj,hf⟩ := binSplit p s n l h t hd hb (List.pairwise_append.mp ord).1
    exact child j hj ⟨hd,xs,e,hf,hc,lo,hi⟩

def Forest (k : ℕ) (c cap : ℝ) (N : ℕ) : Prop :=
  ∀ n ≤ N, Tree k c cap (block cap 1 n) 0 1

theorem forest_sound {k N : ℕ} {c cap : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 4)
    (min : 1 ≤ 2^(k+1)*c) (min' : k = 3 ∨ k = 4 → (k+5:ℝ) ≤ 2^(k+4)*c)
    (hc : 0 ≤ cap) (hn : 1 < (N+1:ℝ)*cap^2)
    (proof : Forest k c cap N) : Below k c := by
  apply residual k c hk hk' min min'
  intro a cand
  obtain ⟨n,l,cell⟩ := roots a cand.sorted cand.norm cap N hc hn
  exact tree_sound (proof n l) a cand cell

theorem from_forests (first : Forest 2 (1/8) (160/1000) 39)
    (second : Forest 3 (1/16) (105/1000) 90)
    (third : Forest 4 (9/256) (105/1000) 90) :
    F (Real.sqrt 2) = 1/8 ∧ F (Real.sqrt 3) = 1/16 ∧ F 2 = 9/256 := by
  apply reduction.mpr
  refine ⟨forest_sound ?_ ?_ ?_ ?_ ?_ ?_ first,forest_sound ?_ ?_ ?_ ?_ ?_ ?_ second,
    forest_sound ?_ ?_ ?_ ?_ ?_ ?_ third⟩ <;> norm_num

end
end HP
