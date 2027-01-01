import JSiteReachControl

/-!
Excluding a store hidden inside ordinary expression or statement syntax.
Inspection deliberately stops at a function body and selected binder
forms. Their root tags have no selected reply or continuation.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Syntactic (t : T) := Stored.Scanned t ∨ t = .fault "index"

abbrev Leaf (k : String) := Index k none []

variable {base : Watch} {x y : T}

theorem syntaxStep (h : Syntactic x) (active : ¬Leaf x.tag) (i : Nat) :
    Syntactic (x.atN i) := by
  rcases h with h|rfl
  · cases h with
    | atom k | value _ =>
      rw [T.atN]
      simp [T.args,atom,Syntactic]
    | @plain k xs _ children =>
      unfold T.atN
      simp only [T.args]
      cases eq : xs[i]? with
      | none => exact .inr rfl
      | some v => exact .inl (children _ (List.mem_of_getElem? eq))
    | _ => exact (active (by simp only [T.tag]; decide +kernel)).elim
  · exact .inr (by simp [T.atN,T.args])

theorem syntaxDirect (h : Syntactic x) : Direct base x := by
  intro k i b hit nonempty
  rcases h with h|rfl
  · cases h with
    | atom _ | value _ =>
      exact (nonempty (by simp [T.atN,T.args,atom])).elim
    | plain ordinary _ =>
      have no := (Bool.and_eq_true _ _ |>.mp ordinary).2
      rw [Option.isNone_iff_eq_none] at no
      change OutSelection.plan _ = none at no
      simp only [T.tag] at hit
      rw [no] at hit
      cases hit
    | _ =>
      change none = some (k,i,b) at hit
      cases hit
  · exact (nonempty (by simp [T.atN,T.args])).elim

theorem syntaxWithin (h : Syntactic x) (path : Within x y) : Syntactic y := by
  induction path with
  | self => exact h
  | descend mem _ ih =>
    apply ih (syntaxStep h _ _)
    intro leaf
    rw [leaf.2.1] at mem
    cases mem

theorem syntaxGate (h : Syntactic x) : Gate base x := by
  intro tag nonempty
  rcases h with h|rfl
  · cases h with
    | atom _ | value _ => exact (nonempty (by simp [T.atN,T.args,atom])).elim
    | @plain k xs ordinary _ =>
      change k = deletion at tag
      subst k
      cases ordinary
    | _ =>
      simp only [T.tag] at tag
      exfalso; revert tag; decide
  · exact (nonempty (by simp [T.atN,T.args])).elim

theorem syntaxControl (h : Stored.Scanned x) : Control base x := by
  intro y path
  have a := syntaxWithin (.inl h) path
  exact ⟨syntaxDirect a,syntaxGate a⟩

theorem expression (x : E .t_expr) (ok : x.val.ok = true) : Control base x.val :=
  syntaxControl (Stored.typed x.property ok)

theorem statement (x : E .t_stat) (ok : x.val.ok = true) : Control base x.val :=
  syntaxControl (Stored.typed x.property ok)

theorem program (x : E .t_prog) (ok : x.val.ok = true) : Control base x.val := by
  have p : Stored.Program x.val := Stored.typed x.property ok
  generalize x.val = raw at p ⊢
  cases p
  exact clear (by change Index "prog_intro" none []; decide +kernel)

end JsProof.JSCert.Typed.Reach
