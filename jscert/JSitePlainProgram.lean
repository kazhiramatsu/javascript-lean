import JSitePlainApply

/-!
The program annotations can change strictness and label fields, but cannot
supply new ordinary values. In particular the nested program traversal
and the "expr_object" case use different sets of children.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem FreeList.front {xs : List T} (h : FreeList xs) {d : T} (fallback : Free d) :
    Free (xs.headD d) := by
  cases xs with
  | nil => exact fallback
  | cons => exact h.1

theorem annotateFree {x b : T} {labs : List T} (h : Free x) (g : Free b) (w : FreeList labs) :
    Free (annotate b labs x) := by
  induction x using T.rec (motive_2 := fun ys => ∀ {b labs}, FreeList ys → Free b →
    FreeList labs → FreeList (ys.map (annotate b labs))) generalizing b labs with
  | val | z | attr | obj | fields | fault =>
    rw [annotate.eq_def]
    exact h
  | nil => trivial
  | cons _ _ ih it =>
    rename_i sub strict labels
    exact ⟨ih sub.1 strict labels,it sub.2 strict labels⟩
  | node k xs ih =>
    rw [Free] at h
    let strict := if k == "prog_intro" && xs.head? == some yes then yes else b
    let labels := if k == "stat_label" then T.node "label_string" [xs.headD absent] :: labs else []
    have hg : Free strict := by
      unfold strict
      split
      · trivial
      · exact g
    have hw : FreeList labels := by
      unfold labels
      split
      · exact ⟨node ⟨h.front (by trivial),trivial⟩,w⟩
      · trivial
    have loop : FreeList (if k == "stat_switch" then (xs.headD nilV).args else labs) := by
      split
      · exact (h.front (by trivial)).parts
      · exact w
    have children := ih h hg hw
    rw [annotate.eq_def]
    dsimp only
    split
    · exact node h
    · split
      · exact node (children.update 0 hg)
      · split
        · exact node (children.update 0 (node ⟨trivial,loop⟩))
        · exact node children

theorem make_add_infos_prog_2 (b : E .t_bool) (p : E .t_prog) (flag : Free b.val) (tree : Free p.val) :
    Free (F.add_infos_prog_2 b p).val :=
  produced (k:="add_infos_prog") (xs:=[b.val,p.val]) (y:=annotate b.val [] p.val)
    r81 rfl (annotateFree tree flag (by trivial))

theorem make_prog_funcdecl_1 (p : E .t_prog) (tree : Free p.val) :
    Free (F.prog_funcdecl_1 p).val := by
  apply produced (k:="prog_funcdecl") (xs:=[p.val])
    (y:=ls ((p.val.atN 1).args.filterMap fun e =>
      if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none))
    r444 rfl
  apply node
  apply FreeList.each
  intro t hit
  obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp hit
  split at eq
  · cases eq
    exact node ((tree.part 1).parts.item mem).parts
  · cases eq

end JsProof.JSCert.Typed.NoSymbols
