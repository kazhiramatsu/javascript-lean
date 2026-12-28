import ObjectRegExpContextExec

/-! The extended engine agrees with the original on all existing
compiled patterns. The result equality includes writes and errors,
even if the lastIndex conversion failed or the receiver is locked. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text Number)
open RegExpCore (Code Hit AnswerId)
open RegExpUnit (Ops)

def liftCode (p : Code) : Rule :=
  ⟨.basic p.pattern,p.captures,p.global,p.sticky,⟨p.fold,false,false⟩⟩

theorem ordinary_search (p : Code) (s : Text) (v : Number) :
    (liftCode p).search s v = p.seek s v := by
  change (if p.start v ≤ s.length then
    walk (RegExpCore.compile p.fold p.pattern) p.sticky (p.start v) (s.drop (p.start v))
    else none) = _
  rw [standard];rfl

theorem ordinary_commit (ops : Ops S) (h : Heap S) (p : Code)
    (i : ObjectId) (s : Text) (r : Option Hit) :
    RegExpCore.commit ops (liftCode p).header s i r h = RegExpCore.commit ops p s i r h := rfl

theorem ordinary (ops : Ops S) (h : Heap S) (p : Code) (i : ObjectId) (s : Text) :
    run ops (liftCode p) h i s = RegExpCore.run ops p h i s := by
  have same : RegExpCore.supported (liftCode p).header s = RegExpCore.supported p s := rfl
  rw [run,RegExpCore.run,same]
  split
  · cases get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel with
    | none => rfl
    | some out =>
      obtain ⟨v,t⟩ := out
      cases v with
      | typeError | throwValue => rfl
      | normal a =>
        dsimp only [Outcome.after,Option.bind,Outcome.bind]
        cases Strings.toNumber ops.strings t a with
        | none => rfl
        | some num =>
          obtain ⟨result,u⟩ := num
          cases result with
          | typeError | throwValue => rfl
          | normal n =>
            change RegExpCore.commit ops _ _ _ ((liftCode p).search s n) _ = _
            rw [ordinary_search,ordinary_commit]
  · rfl

theorem old_iff {ops : Ops S} :
    Executed ops (liftCode p) h i s result ↔ RegExpCore.Executed ops p h i s result := by
  rw [← run_iff,ordinary,RegExpCore.run_iff]

end JsProof.Objects.RegExpContext
