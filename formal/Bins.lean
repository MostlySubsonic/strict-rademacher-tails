import formal.Controls
namespace HP
open Pilot
noncomputable section

abbrev Box := List (ℝ × ℝ)

def Fits : Box → List ℝ → Prop :=
  List.Forall₂ (fun p x => p.1 ≤ x ∧ x ≤ p.2)

def block (l h : ℝ) (n : ℕ) : Box := List.replicate n (l,h)

theorem tighten (n : ℕ) (l h t : ℝ) (s : Box) (a : List ℝ)
    (ha : Fits (block l h n ++ s) a) (ht : ∀ x ∈ a, x ≤ t) :
    Fits (block l t n ++ s) a := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    simp only [block,List.replicate_succ,List.cons_append] at ha ⊢
    cases a with
    | nil => cases ha
    | cons x a =>
      obtain ⟨hx,hw⟩ := List.forall₂_cons.mp ha
      exact List.forall₂_cons.mpr ⟨⟨hx.1,ht _ (List.mem_cons_self ..)⟩,
        ih _ hw (fun y hy => ht _ (List.mem_cons_of_mem _ hy))⟩

theorem blockSplit (n : ℕ) (l h t : ℝ) (s : Box) (a : List ℝ)
    (ha : Fits (block l h n ++ s) a) (ho : a.Pairwise (· ≥ ·)) :
    ∃ j ≤ n, Fits (block t h j ++ block l t (n-j) ++ s) a := by
  induction n generalizing a with
  | zero => exact ⟨0,le_rfl,ha⟩
  | succ n ih =>
    cases a with
    | nil =>
      simp only [block,List.replicate_succ,List.cons_append] at ha
      cases ha
    | cons x a =>
      obtain ⟨hx,hw⟩ := List.pairwise_cons.mp ho
      rcases le_total x t with low|hi
      · have u : ∀ y ∈ x::a, y ≤ t := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact low
          · exact (hx _ hy).trans low
        refine ⟨0,Nat.zero_le _,?_⟩
        simpa [block] using tighten _ _ _ _ _ _ ha u
      · simp only [block,List.replicate_succ,List.cons_append] at ha
        obtain ⟨hp,hq⟩ := List.forall₂_cons.mp ha
        obtain ⟨j,hj,hf⟩ := ih _ hq hw
        refine ⟨j+1,by omega,?_⟩
        rw [Nat.succ_sub_succ_eq_sub]
        simp only [block,List.replicate_succ,List.cons_append]
        exact List.forall₂_cons.mpr ⟨⟨hi,hp.2⟩,hf⟩

theorem binSplit (p s : Box) (n : ℕ) (l h t : ℝ) (a : List ℝ)
    (ha : Fits (p ++ block l h n ++ s) a) (ho : a.Pairwise (· ≥ ·)) :
    ∃ j ≤ n, Fits (p ++ block t h j ++ block l t (n-j) ++ s) a := by
  induction p generalizing a with
  | nil => exact blockSplit n l h t s a ha ho
  | cons i p ih =>
    simp only [List.cons_append] at ha ⊢
    cases a with
    | nil => cases ha
    | cons x a =>
      obtain ⟨hp,hq⟩ := List.forall₂_cons.mp ha
      obtain ⟨j,hj,hf⟩ := ih _ hq (List.pairwise_cons.mp ho).2
      exact ⟨j,hj,List.forall₂_cons.mpr ⟨hp,hf⟩⟩

def InCell (b : Box) (v u cap : ℝ) (a : List ℝ) : Prop :=
  ∃ head xs : List ℝ, a = head ++ xs ∧ Fits b head ∧ (∀ x ∈ xs, x ≤ cap) ∧
    v ≤ energy xs ∧ energy xs ≤ u

theorem cut (cap : ℝ) (a : List ℝ) (ho : a.Pairwise (· ≥ ·)) (he : energy a ≤ 1) :
    ∃ head xs : List ℝ, a = head ++ xs ∧ Fits (block cap 1 head.length) head ∧
      (∀ x ∈ xs, x ≤ cap) := by
  induction a with
  | nil => exact ⟨[],[],rfl,List.Forall₂.nil,by simp⟩
  | cons x a ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp ho
    rcases le_total x cap with low|hi
    · refine ⟨[],x::a,rfl,List.Forall₂.nil,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact low
      · exact (hx _ hy).trans low
    · rw [energy] at he
      obtain ⟨b,xs,rfl,hb,hxs⟩ := ih hs (by nlinarith)
      refine ⟨x::b,xs,rfl,?_,hxs⟩
      simp only [block,List.length_cons,List.replicate_succ]
      exact List.forall₂_cons.mpr ⟨⟨hi,by
        change x ≤ (1:ℝ)
        nlinarith [energy_nonneg (b++xs)]⟩,hb⟩

theorem head_lower (b : List ℝ) (cap : ℝ) (hc : 0 ≤ cap)
    (hb : Fits (block cap 1 b.length) b) :
    b.length * cap^2 ≤ energy b := by
  induction b with
  | nil => simp [energy]
  | cons x b ih =>
    simp only [block,List.length_cons,List.replicate_succ] at hb
    obtain ⟨hx,hs⟩ := List.forall₂_cons.mp hb
    rw [List.length_cons,Nat.cast_succ,energy]
    linarith [ih hs,pow_le_pow_left₀ hc hx.1 2]

theorem roots (a : List ℝ) (ho : Sorted a) (he : energy a = 1)
    (cap : ℝ) (N : ℕ) (hc : 0 ≤ cap) (hn : 1 < (N+1:ℝ)*cap^2) :
    ∃ n ≤ N, InCell (block cap 1 n) 0 1 cap a := by
  obtain ⟨b,xs,rfl,hb,hxs⟩ := cut cap a ho.1 he.le
  rw [energyAppend] at he
  refine ⟨b.length,?_,b,xs,rfl,hb,hxs,energy_nonneg _,by linarith [energy_nonneg b]⟩
  by_contra! h
  have hl : (N+1:ℝ) ≤ b.length := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg cap),head_lower _ _ hc hb,energy_nonneg xs]

end
end HP
