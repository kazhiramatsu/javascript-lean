import Test262OperatorHooksStore

/-!
Ordinary conversion, exact effect order and projection to the caller's TypeError prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

theorem global_read (o log) :
    Get deny (heap o true log) 9 (key "object") (.object 9) (heap o true log).nodes.length
      (.normal (.object 2),heap o true log) := get_iff.mpr rfl

theorem receiver {o h f self args out} (run : call o h f self args = some out) :
    self = .object 2 ∧ args = [] := by
  unfold call at run
  split at run
  next ok => exact ok
  next => cases run

theorem converted (o bound log) :
    Conversion.Exotic.Converts (ops o) Symbols.Constant.toPrimitive.id
      (heap o bound log) (some .number) (.object 2) (project o (heap o bound log)) := by
  apply Conversion.Exotic.run_iff.mp
  cases o with
  | direct p other => cases p <;> cases other <;> rfl
  | both second | fallback second =>
    cases second with
    | atom p => cases p <;> rfl
    | fresh => rfl

theorem projection (o bound log) :
    Conversion.Exotic.run (ops o) Symbols.Constant.toPrimitive.id
      (heap o bound log) (some .number) (.object 2) = some (project o (heap o bound log)) :=
  Conversion.Exotic.run_iff.mpr (converted o bound log)

def Literal.trace : Literal → Trace
  | .direct .. => [.value]
  | .both _ => [.value,.string]
  | .fallback _ => [.inherited,.string]

theorem events (o b prev) :
    (project o (heap o b prev)).2.extra = prev ++ o.trace := by
  cases o with
  | direct => rfl
  | both y | fallback y =>
    cases y <;> exact List.append_assoc prev _ _

theorem preserved {o b events out}
    (h : Conversion.Exotic.Converts (ops o) Symbols.Constant.toPrimitive.id
      (heap o b events) (some .number) (.object 2) out) :
    out.2.extra = events ++ o.trace := by
  rw [h.unique (converted o b events)]
  exact OperatorHooks.events o b events

theorem throws {s other b prev} :
    let o := Literal.direct (.raises s) other
    project o (heap o b prev) =
      (.throwValue (.primitive (.text s)),heap o b (prev ++ [.value])) := rfl

theorem mismatch (b prev) :
    let o := Literal.both .fresh
    let result := project o (heap o b prev)
    result.1 = .typeError ∧ (world result.2).instanceTest (.object 7) 5 = some true ∧
      result.2.nodes.length = (heap o b prev).nodes.length + 2 := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.OperatorHooks
