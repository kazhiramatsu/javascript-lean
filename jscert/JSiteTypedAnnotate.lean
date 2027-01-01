import JSiteTypedScan

/-!
add_infos_prog rewrites label lists and propagates strictness through
function bodies. A computed program may be rewritten repeatedly. Its
binding positions remain textual through every such rewrite.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option backward.match.sparseCases false

variable {x : T} {xs : List T}

theorem Textual.mark (h : Textual x) (s : T) (l : List T) : annotate s l x = x := by
  obtain ⟨u,rfl⟩ := h
  rw [annotate.eq_def]
  rfl

theorem Params.mark (h : Params x) (s : T) (l : List T) : annotate s l x = x := by
  obtain ⟨ys,rfl,all⟩ := h
  unfold ls
  rw [annotate.eq_def]
  change T.node "list" (ys.map (annotate s [])) = T.node "list" ys
  exact congrArg _ (List.map_congr_left (g:=id) (fun y seen => (all y seen).mark s []) |>.trans
    (List.map_id ys))

theorem Rows.mark (h : Rows x) (s : T) (l : List T) : Rows (annotate s l x) := by
  obtain ⟨ys,rfl,all⟩ := h
  unfold ls
  rw [annotate.eq_def]
  refine ⟨ys.map (annotate s []),rfl,?_⟩
  intro v mem
  obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,w,rfl⟩ := all y hit
  unfold pair
  rw [annotate.eq_def]
  change ∃ a b, pair (annotate s [] (units u)) (annotate s [] w) = pair (units a) b
  rw [Textual.mark (x:=units u) ⟨u,rfl⟩]
  exact ⟨_,_,rfl⟩

def Labels (xs : List T) := ∀ x ∈ xs, Scanned x

theorem Labels.empty : Labels [] := fun _ mem => nomatch mem

theorem Labels.add (v : Scanned x) (h : Labels xs) : Labels (x :: xs) := by
  intro u mem
  rcases List.mem_cons.mp mem with rfl|hit
  · exact v
  · exact h u hit

theorem Labels.overwrite (h : Labels xs) (v : Scanned x) : Labels (xs.set 0 x) := by
  cases xs with
  | nil => exact Labels.empty
  | cons a rest => exact Labels.add v fun y mem => h y (List.mem_cons_of_mem _ mem)

theorem Labels.front (h : Labels xs) : Scanned (xs.headD absent) := by
  cases xs with
  | nil => exact .atom _
  | cons a rest => exact h a (List.mem_cons_self)

theorem Scanned.mark {x : T} (h : Scanned x) (strict : T) (hs : Scanned strict)
    {ls' : List T} (hl : Labels ls') : Scanned (annotate strict ls' x) := by
  induction h generalizing strict ls' with
  | atom k =>
    unfold Concrete.atom
    rw [annotate.eq_def]
    dsimp only
    split <;> first | exact Scanned.atom k | split <;> first | exact Scanned.atom k |
      split <;> exact Scanned.atom k
  | value =>
    rw [annotate.eq_def]
    exact .value _
  | stop =>
    rw [annotate.eq_def]
    exact .stop _ _
  | function =>
    rw [annotate.eq_def]
    exact .function _ _ _
  | @plain k xs normal all ih =>
    let b := if k == "prog_intro" && xs.head? == some yes then yes else strict
    let next := if k == "stat_label" then T.node "label_string" [xs.headD absent] :: ls' else []
    let ys := xs.map (annotate b next)
    have flagOk : Scanned b := by
      unfold b
      split
      · exact .value _
      · exact hs
    have nextOk : Labels next := by
      unfold next
      split
      · exact Labels.add (Scanned.single rfl (Labels.front all)) hl
      · exact Labels.empty
    have children : Labels ys := by
      intro y mem
      obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
      exact ih v hit b flagOk nextOk
    have other : (k == "stat_switch") = false := by
      by_cases eq : k = "stat_switch"
      · subst k
        cases normal
      · exact beq_eq_false_iff_ne.mpr eq
    rw [annotate.eq_def]
    dsimp only
    split
    · exact .plain normal all
    · split
      · exact .plain normal (children.overwrite flagOk)
      · split
        · simp only [other,Bool.false_eq_true,ite_false]
          exact .plain normal (children.overwrite (.list (Labels.add (.atom _) hl)))
        · exact .plain normal children
  | declare rows =>
    rw [annotate.eq_def]
    exact .declare (rows.mark strict [])
  | forVar rows _ _ _ _ _ _ v a b s =>
    rw [annotate.eq_def]
    exact .forVar (rows.mark strict []) (.list (Labels.add (.atom _) hl))
      (v strict hs Labels.empty) (a strict hs Labels.empty) (b strict hs Labels.empty)
      (s strict hs Labels.empty)
  | @forIn l n a e s name _ _ _ _ _ ha he ht =>
    have text : Textual (annotate strict [] n) := by rwa [name.mark]
    rw [annotate.eq_def]
    exact .forIn text (.list (Labels.add (.atom _) hl)) (ha strict hs Labels.empty)
      (he strict hs Labels.empty) (ht strict hs Labels.empty)
  | switch labels _ _ _ e b =>
    rw [annotate.eq_def]
    exact .switch (Labels.add (.atom _) labels) (e strict hs Labels.empty) (b strict hs Labels.empty)

end JsProof.JSCert.Typed.Stored
