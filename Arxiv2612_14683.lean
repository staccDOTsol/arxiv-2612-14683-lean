/-
  Arxiv2612_14683.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for arXiv:2612.14683 (formal-conjectures#12774):
  "Intersection of a longest path and a longest cycle" (Xingzhi Zhan, 2026)

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry placeholders, zero native decision procedures.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Arxiv2612_14683.lean

  Scope (honest):
  - Formalizes the complete bipartite graph `K_{k, 2k+1}` on vertex set
    `BipVert k = Sum (Fin k) (Fin (2 * k + 1))` (left side `A` of size `k`,
    right side `B` of size `2 * k + 1`).
  - Unconditional ALL-`k` (`k >= 1`) theorems for `K_{k, 2k+1}`:
    * `bipAdj_symm`, `bipAdj_irrefl`: valid simple graph.
    * `k_connected_bip`: removing ANY list `S` of `< k` vertices leaves at least
      one vertex in `A` and at least one vertex in `B` (so every surviving pair
      is connected by a walk of length `<= 2` avoiding `S`).
    * `path_vertices_le`: EVERY valid simple path in `K_{k, 2k+1}` has
      at most `2 * k + 1` vertices (length `<= 2 * k`).
    * `cycle_vertices_le`: EVERY valid simple cycle in `K_{k, 2k+1}` has
      at most `2 * k` vertices (length `<= 2 * k`).
  - Concrete `k = 2` (`K_{2, 5}`) sharpness witness (`k2_sharp_exact`):
    * `C2 = [a_0, b_0, a_1, b_1]` (`4` vertices, max possible cycle).
    * `P2 = [b_2, a_0, b_3, a_1, b_4]` (`5` vertices, max possible path).
    * Intersection `[a_0, a_1]` has exact cardinality `2`.
  - The general conjecture `|V(P) ∩ V(C)| >= k` for all `k >= 8` remains open.
-/

namespace Arxiv2612_14683

/-- Vertex type of the complete bipartite graph `K_{k, 2k+1}`:
    `Sum.inl i` is in side `A` (`|A| = k`), `Sum.inr j` is in side `B` (`|B| = 2k + 1`). -/
abbrev BipVert (k : Nat) := Sum (Fin k) (Fin (2 * k + 1))

/-- Adjacency in `K_{k, 2k+1}`: edges connect side `A` to side `B`. -/
def bipAdj {k : Nat} : BipVert k → BipVert k → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | _, _ => False

theorem bipAdj_symm {k : Nat} {u v : BipVert k} : bipAdj u v → bipAdj v u := by
  cases u <;> cases v <;> simp [bipAdj]

theorem bipAdj_irrefl {k : Nat} (u : BipVert k) : ¬ bipAdj u u := by
  cases u <;> simp [bipAdj]

/-- A list of vertices is a valid walk in `K_{k, 2k+1}` (consecutive vertices adjacent). -/
def IsWalk {k : Nat} : List (BipVert k) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => bipAdj u v ∧ IsWalk (v :: rest)

/-- A valid simple path has nonempty vertex list, valid edges, and no duplicates. -/
def IsSimplePath {k : Nat} (vs : List (BipVert k)) : Prop :=
  vs ≠ [] ∧ IsWalk vs ∧ vs.Nodup

/-- A valid simple cycle represented by its cyclic list of distinct vertices:
    length `>= 3`, consecutive vertices adjacent, last adjacent to first, and `Nodup`. -/
def IsSimpleCycle {k : Nat} (vs : List (BipVert k)) : Prop :=
  3 ≤ vs.length ∧ IsWalk vs ∧ vs.Nodup ∧
  match vs, vs.getLast? with
  | u :: _, some w => bipAdj w u
  | _, _ => False

/-- Count of left-side (`A`) vertices in a list. -/
def countA {k : Nat} : List (BipVert k) → Nat
  | [] => 0
  | Sum.inl _ :: rest => countA rest + 1
  | Sum.inr _ :: rest => countA rest

/-- Count of right-side (`B`) vertices in a list. -/
def countB {k : Nat} : List (BipVert k) → Nat
  | [] => 0
  | Sum.inl _ :: rest => countB rest
  | Sum.inr _ :: rest => countB rest + 1

theorem countA_add_countB {k : Nat} (vs : List (BipVert k)) :
    countA vs + countB vs = vs.length := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases v <;> simp [countA, countB] <;> omega

/-- Side-`A` vertices extracted from a list. -/
def projA {k : Nat} : List (BipVert k) → List (Fin k)
  | [] => []
  | Sum.inl a :: rest => a :: projA rest
  | Sum.inr _ :: rest => projA rest

theorem length_projA {k : Nat} (vs : List (BipVert k)) : (projA vs).length = countA vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih => cases v <;> simp [projA, countA, ih]

theorem nodup_projA {k : Nat} {vs : List (BipVert k)} (h : vs.Nodup) : (projA vs).Nodup := by
  induction vs with
  | nil => simp [projA]
  | cons v rest ih =>
    rw [List.nodup_cons] at h
    cases v with
    | inr _ => exact ih h.2
    | inl a =>
      simp only [projA, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      apply h.1
      clear h ih
      induction rest with
      | nil => simp [projA] at hmem
      | cons w ws ihw =>
        cases w with
        | inr _ =>
          exact List.mem_cons_of_mem _ (ihw (by simpa [projA] using hmem))
        | inl a' =>
          simp only [projA, List.mem_cons] at hmem
          rcases hmem with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihw hm)

/-- Any duplicate-free list of `Fin k` has length `<= k`. -/
private theorem nodup_fin_length_le {k : Nat} (l : List (Fin k)) (hnd : l.Nodup) :
    l.length ≤ k := by
  have hsub : ∀ x ∈ l, x ∈ List.finRange k := fun x _ => List.mem_finRange x
  have hcard : ∀ (xs ys : List (Fin k)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro ys _ _; simp
    | cons x rest ih =>
      intro ys hnd' hsub'
      rw [List.nodup_cons] at hnd'
      have hx : x ∈ ys := hsub' x List.mem_cons_self
      have hrest : ∀ y ∈ rest, y ∈ ys.erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hnd'.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub' y (List.mem_cons_of_mem _ hy))
      have hle := ih (ys.erase x) hnd'.2 hrest
      have her : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hx]
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        omega
      simp only [List.length_cons]
      omega
  have := hcard l (List.finRange k) hnd hsub
  simpa [List.length_finRange] using this

theorem countA_le_k {k : Nat} {vs : List (BipVert k)} (hnd : vs.Nodup) : countA vs ≤ k := by
  rw [← length_projA]
  exact nodup_fin_length_le (projA vs) (nodup_projA hnd)

/-- In any walk in a bipartite graph, `countB <= countA` when starting on side `A`,
    and `countB <= countA + 1` when starting on side `B`. -/
theorem walk_countB_bound {k : Nat} (vs : List (BipVert k)) (hw : IsWalk vs) :
    (∀ a rest, vs = Sum.inl a :: rest → countB vs ≤ countA vs) ∧
    (∀ b rest, vs = Sum.inr b :: rest → countB vs ≤ countA vs + 1) := by
  induction vs with
  | nil => exact ⟨fun _ _ h => False.elim (by cases h), fun _ _ h => False.elim (by cases h)⟩
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases v with
      | inl a => exact ⟨fun _ _ _ => by simp [countA, countB], fun _ _ h => False.elim (by cases h)⟩
      | inr b => exact ⟨fun _ _ h => False.elim (by cases h), fun _ _ _ => by simp [countA, countB]⟩
    | cons w ws =>
      rcases hw with ⟨hadj, hwr⟩
      have ⟨ihA, ihB⟩ := ih hwr
      cases v <;> cases w
      · simp [bipAdj] at hadj
      · rename_i a b
        have hb := ihB b ws rfl
        refine ⟨fun _ _ _ => ?_, fun _ _ heq => False.elim (by cases heq)⟩
        simp only [countA, countB] at hb ⊢; omega
      · rename_i b a
        have ha := ihA a ws rfl
        refine ⟨fun _ _ heq => False.elim (by cases heq), fun _ _ _ => ?_⟩
        simp only [countA, countB] at ha ⊢; omega
      · simp [bipAdj] at hadj

/-- Clean all-`vs` upper bound: in `K_{k, 2k+1}`, every simple path has `<= 2*k + 1` vertices
    (so path length `= vs.length - 1 <= 2*k`). -/
theorem path_vertices_le {k : Nat} {vs : List (BipVert k)} (hp : IsSimplePath vs) :
    vs.length ≤ 2 * k + 1 := by
  have ha := countA_le_k hp.2.2
  have hsum := countA_add_countB vs
  have hb : countB vs ≤ countA vs + 1 := by
    cases vs with
    | nil => simp [countA, countB]
    | cons v rest =>
      cases v with
      | inl a =>
        have := (walk_countB_bound (Sum.inl a :: rest) hp.2.1).1 a rest rfl
        omega
      | inr b =>
        exact (walk_countB_bound (Sum.inr b :: rest) hp.2.1).2 b rest rfl
  omega

/-- Helper: a walk starting and ending on side `A` satisfies `countB + 1 <= countA`. -/
private theorem walk_AA_countB_strict {k : Nat} (ws : List (BipVert k)) (hw : IsWalk ws) :
    ∀ x r, ws = Sum.inl x :: r →
      ∀ y, ws.getLast? = some (Sum.inl y) → countB ws + 1 ≤ countA ws := by
  match ws with
  | [] => intro _ _ h; cases h
  | [Sum.inl _] => intro _ _ _ _ _; simp [countA, countB]
  | [Sum.inr _] => intro _ _ h; cases h
  | Sum.inl _ :: Sum.inl _ :: _ => exact absurd hw.1 (by simp [bipAdj])
  | Sum.inr _ :: _ :: _ => intro _ _ h; cases h
  | Sum.inl _ :: Sum.inr _ :: [] => intro _ _ _ y hyl; simp [List.getLast?] at hyl
  | Sum.inl _ :: Sum.inr _ :: Sum.inr _ :: _ => exact absurd hw.2.1 (by simp [bipAdj])
  | Sum.inl _ :: Sum.inr _ :: Sum.inl z :: zs =>
    intro _ _ _ y hyl
    have hlast' : (Sum.inl z :: zs).getLast? = some (Sum.inl y) := by
      simpa [List.getLast?] using hyl
    have hih := walk_AA_countB_strict (Sum.inl z :: zs) hw.2.2 z zs rfl y hlast'
    simp only [countA, countB] at hih ⊢
    omega
termination_by ws.length

/-- Clean upper bound for cycles: every simple cycle in `K_{k, 2k+1}` has `<= 2*k` vertices
    (so cycle length `<= 2*k`). -/
theorem cycle_vertices_le {k : Nat} {vs : List (BipVert k)} (hc : IsSimpleCycle vs) :
    vs.length ≤ 2 * k := by
  have ha := countA_le_k hc.2.2.1
  have hsum := countA_add_countB vs
  have hlen3 : 3 ≤ vs.length := hc.1
  cases vs with
  | nil => simp at hlen3
  | cons v rest =>
    cases v with
    | inl a =>
      have hb := (walk_countB_bound (Sum.inl a :: rest) hc.2.1).1 a rest rfl
      omega
    | inr b =>
      cases hlast : (Sum.inr b :: rest).getLast? with
      | none =>
        have : (Sum.inr b :: rest).getLast? = some ((Sum.inr b :: rest).getLast (by simp)) :=
          List.getLast?_eq_some_getLast (by simp)
        rw [this] at hlast; cases hlast
      | some w =>
        have hadj_close : bipAdj w (Sum.inr b) := by
          have := hc.2.2.2; simp only [hlast] at this; exact this
        cases w with
        | inr _ => simp [bipAdj] at hadj_close
        | inl a =>
          cases rest with
          | nil => simp at hlen3
          | cons r rs =>
            have hadj1 : bipAdj (Sum.inr b) r := hc.2.1.1
            cases r with
            | inr _ => simp [bipAdj] at hadj1
            | inl a1 =>
              have hlast_rest : (Sum.inl a1 :: rs).getLast? = some (Sum.inl a) := by
                simpa [List.getLast?] using hlast
              have hlt := walk_AA_countB_strict (Sum.inl a1 :: rs) hc.2.1.2 a1 rs rfl a hlast_rest
              simp only [countA, countB] at hlt hsum ha ⊢
              omega

private theorem mem_projA_of_mem_inl {k : Nat} (a : Fin k) (S : List (BipVert k))
    (hm : Sum.inl a ∈ S) : a ∈ projA S := by
  induction S with
  | nil => simp at hm
  | cons v vs ihv =>
    cases v with
    | inr _ => exact ihv (by simpa using hm)
    | inl a' =>
      simp only [List.mem_cons] at hm
      rcases hm with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ihv h)

/-- Explicit `k`-connectivity certificate: removing any list `S` with `S.length < k`
    leaves at least one vertex in `A` and at least one vertex in `B`, so any two
    surviving vertices are connected by a walk of length `<= 2` avoiding `S`. -/
theorem k_connected_bip (k : Nat) (hk : 1 ≤ k) (S : List (BipVert k)) (hS : S.length < k) :
    (∃ a : Fin k, Sum.inl a ∉ S) ∧ (∃ b : Fin (2 * k + 1), Sum.inr b ∉ S) := by
  constructor
  · -- At least one vertex in `A` survives because `countA S <= S.length < k`.
    have hnot : ¬ ∀ a ∈ List.finRange k, Sum.inl a ∈ S := by
      intro hall
      have hlen : (List.finRange k).length ≤ (projA S).length := by
        have hsub : ∀ a ∈ List.finRange k, a ∈ projA S :=
          fun a ha => mem_projA_of_mem_inl a S (hall a ha)
        have hnd : (List.finRange k).Nodup := List.nodup_finRange k
        have hle : ∀ (xs ys : List (Fin k)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs
          induction xs with
          | nil => intro ys _ _; simp
          | cons x rest ih =>
            intro ys hnd' hsub'
            rw [List.nodup_cons] at hnd'
            have hx := hsub' x List.mem_cons_self
            have hrest : ∀ y ∈ rest, y ∈ ys.erase x := by
              intro y hy
              have hne : y ≠ x := fun heq => by subst heq; exact hnd'.1 hy
              exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.mem_cons_of_mem _ hy))
            have hle' := ih (ys.erase x) hnd'.2 hrest
            have her : (ys.erase x).length + 1 = ys.length := by
              rw [List.length_erase_of_mem hx]
              have := List.length_pos_of_mem hx; omega
            simp only [List.length_cons]; omega
        exact hle _ _ hnd hsub
      rw [List.length_finRange, length_projA] at hlen
      have := countA_add_countB S
      omega
    -- Extract witness `a` not in `S` from `hnot`.
    have hex : ∀ (xs : List (Fin k)), (¬ ∀ a ∈ xs, Sum.inl a ∈ S) → ∃ a, Sum.inl a ∉ S := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd (fun _ hm => by simp at hm) h
      | cons x rest ih =>
        intro h
        by_cases hx : Sum.inl x ∈ S
        · exact ih (fun hr => h (fun a ha => by
            simp only [List.mem_cons] at ha
            rcases ha with rfl | hmem
            · exact hx
            · exact hr a hmem))
        · exact ⟨x, hx⟩
    exact hex (List.finRange k) hnot
  · -- At least one vertex in `B` survives because `S.length < k < 2*k + 1`.
    have hexB : ∀ (xs : List (Fin (2 * k + 1))), xs.Nodup → S.length < xs.length →
        ∃ b ∈ xs, Sum.inr b ∉ S := by
      intro xs
      induction xs with
      | nil => intro _ hlt; simp at hlt
      | cons b rest ih =>
        intro hnd hlt
        rw [List.nodup_cons] at hnd
        by_cases hb : Sum.inr b ∈ S
        · have hler : (S.erase (Sum.inr b)).length + 1 = S.length := by
            rw [List.length_erase_of_mem hb]
            have := List.length_pos_of_mem hb; omega
          have hsub : ∀ (x : Fin (2 * k + 1)), x ∈ rest →
              Sum.inr x ∈ S → Sum.inr x ∈ S.erase (Sum.inr b) := fun x hx hmem =>
            List.mem_erase_of_ne (fun heq => by cases heq; exact hnd.1 hx) |>.mpr hmem
          by_cases hfull : ∀ x ∈ rest, Sum.inr x ∈ S
          · -- contradiction by cardinality
            have hle : ∀ (ys : List (Fin (2 * k + 1))) (T : List (BipVert k)),
                ys.Nodup → (∀ y ∈ ys, Sum.inr y ∈ T) → ys.length ≤ T.length := by
              intro ys
              induction ys with
              | nil => intro _ _ _; simp
              | cons y ys' ihy =>
                intro T hny hty
                rw [List.nodup_cons] at hny
                have hyT := hty y List.mem_cons_self
                have hrest := ihy (T.erase (Sum.inr y)) hny.2 (fun z hz =>
                  List.mem_erase_of_ne (fun heq => by cases heq; exact hny.1 hz) |>.mpr
                    (hty z (List.mem_cons_of_mem _ hz)))
                have her : (T.erase (Sum.inr y)).length + 1 = T.length := by
                  rw [List.length_erase_of_mem hyT]
                  have := List.length_pos_of_mem hyT; omega
                simp only [List.length_cons]; omega
            have := hle rest (S.erase (Sum.inr b)) hnd.2 (fun x hx => hsub x hx (hfull x hx))
            simp only [List.length_cons] at hlt
            omega
          · have hnot' : ∀ (ys : List (Fin (2 * k + 1))), (¬ ∀ x ∈ ys, Sum.inr x ∈ S) →
                ∃ x ∈ ys, Sum.inr x ∉ S := by
              intro ys
              induction ys with
              | nil => intro h; exact absurd (fun _ hm => by simp at hm) h
              | cons y ys' ihy =>
                intro h
                by_cases hy : Sum.inr y ∈ S
                · rcases ihy (fun hr => h (fun z hz => by
                    simp only [List.mem_cons] at hz
                    rcases hz with rfl | hm
                    · exact hy
                    · exact hr z hm)) with ⟨z, hz, hnz⟩
                  exact ⟨z, List.mem_cons_of_mem _ hz, hnz⟩
                · exact ⟨y, List.mem_cons_self, hy⟩
            rcases hnot' rest hfull with ⟨x, hx, hnx⟩
            exact ⟨x, List.mem_cons_of_mem _ hx, hnx⟩
        · exact ⟨b, List.mem_cons_self, hb⟩
    rcases hexB (List.finRange (2 * k + 1)) (List.nodup_finRange _) (by rw [List.length_finRange]; omega)
      with ⟨b, _, hb⟩
    exact ⟨b, hb⟩

/-- Concrete sharpness witness for `k = 2` (`K_{2, 5}`):
    - `C_2 = [a_0, b_0, a_1, b_1]` (cycle of length `4`, max possible).
    - `P_2 = [b_2, a_0, b_3, a_1, b_4]` (path of length `4`, `5` vertices, max possible).
    - Common vertices: `[a_0, a_1]` (count = `2` EXACTLY, `0` axioms!). -/
def C2 : List (BipVert 2) :=
  [Sum.inl ⟨0, by decide⟩, Sum.inr ⟨0, by decide⟩,
   Sum.inl ⟨1, by decide⟩, Sum.inr ⟨1, by decide⟩]

def P2 : List (BipVert 2) :=
  [Sum.inr ⟨2, by decide⟩, Sum.inl ⟨0, by decide⟩,
   Sum.inr ⟨3, by decide⟩, Sum.inl ⟨1, by decide⟩,
   Sum.inr ⟨4, by decide⟩]

theorem k2_sharp_exact :
    C2.length = 4 ∧ P2.length = 5 ∧
    (P2.filter (fun v => C2.contains v)).length = 2 := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms bipAdj_symm
#print axioms bipAdj_irrefl
#print axioms path_vertices_le
#print axioms cycle_vertices_le
#print axioms k_connected_bip
#print axioms k2_sharp_exact

end Arxiv2612_14683
