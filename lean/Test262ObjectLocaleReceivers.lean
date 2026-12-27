import Test262ObjectLocale

/-!
Observe every source-level callback. Both the directly installed method
and the getter-returned closure receive the primitive. Ordinary sloppy
functions box it on entry. A strict function preserves it. The getter
stores its result in the captured binding for the second call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def entered (h : World) : Event → Option (V × V)
  | .entered _ supplied bound => some (supplied,typeof h bound)
  | _ => none

def observe (strict : Bool) (update : Patch) (b : Bool) : Option (V × List (V × V)) := do
  let h ← patch (initial strict) update
  let (.normal value,t) ← methodCall h true (.boolean b) | none
  return (value,t.extra.events.reverse.filterMap (entered t))

def boundType (strict : Bool) := if strict then str "boolean" else str "object"

theorem method_receives (strict b : Bool) :
    observe strict .method b = some (boundType strict,[(flag b,boundType strict)]) := by
  cases strict <;> cases b <;> rfl

theorem getter_receives (strict b : Bool) (localName : String) :
    observe strict (.getter localName) b = some (boundType strict,
      [(flag b,boundType strict),(flag b,boundType strict)]) := by
  cases strict <;> cases b <;> rfl

theorem distinct (b : Bool) (x : String) :
    observe true (.getter x) b ≠ observe false (.getter x) b := by
  rw [getter_receives,getter_receives]
  intro eq
  have ne : str "boolean" ≠ str "object" := by decide
  exact ne (congrArg Prod.fst (Option.some.inj eq))

theorem reserved_arguments (h : World) (receiver : V) (args : List V) :
    outer.call h localeId receiver args =
      Invocation.invoke inner h receiver stringKey [] := rfl
end JsProof.Test262.ObjectLocale
