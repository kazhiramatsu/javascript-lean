import Test262RegExpAttempt

/-! RegExp literal execution uses the shared non-Unicode RegExp
matcher, its fresh object and intrinsic exec lookup. No assumptions
about constructor legacy slots are used by this computation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpConsistency
open Objects Values
open RegExpCursor (create initial)

structure Match where
  source : String
  input : Text
  deriving Repr, Lean.ToExpr

def success (m : Match) : Option ObjectId := do
  let source ← RegExpSyntax.literal m.source
  let (c,h) := create source initial
  let (.normal (some id),_) ← RegExpAttempt.exec false c h m.input | none
  return id

def Executed (m : Match) : Prop :=
  ∃ source, RegExpSyntax.literal m.source = some source ∧
    let (c,h) := create source initial
    initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧ c.code = source.code ∧
      (RegExpCursor.Method.exec.lookup c.id).Read h ∧
      ∃ id t, RegExpAttempt.Executed false c h m.input (.normal (some id),t)

theorem executed {m} (ok : (success m).isSome = true) : Executed m := by
  cases found : success m with
  | none => rw [found] at ok; cases ok
  | some id =>
    unfold success at found
    obtain ⟨s,parsed,rest⟩ := Assign.bind_some_iff.mp found
    obtain ⟨⟨reply,t⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨fresh,brand,code⟩ := RegExpCursor.allocated s initial
    refine ⟨s,parsed,fresh,brand,code,RegExpCursor.lookup s .exec,?_⟩
    cases reply with
    | normal r =>
      cases r with
      | some j => exact ⟨j,t,RegExpAttempt.exec_iff.mp ran⟩
      | none => cases done
    | _ => cases done

end JsProof.Test262.RegExpConsistency
