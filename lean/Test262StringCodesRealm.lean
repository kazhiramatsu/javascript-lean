import Test262GeneratorMetaRealm
import Test262StringCodesTrace
import Test262StringCallArgument

/-! The projected global object, String constructor and its two static
methods are linked by ordinary properties. Callee selection precedes
evaluation of all actual arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace JsProof.Test262.StringCodes
open Objects
open PrimitiveHome (key)
open StringScripts (World getter)

def Method.name : Method → String
  | .units => "fromCharCode"
  | .points => "fromCodePoint"

def Method.id : Method → ObjectId
  | .units => 36
  | .points => 37

def Method.listed (m : Method) :=
  Properties.Method.mk ["String"] m.name m.name 1 ∈ Properties.standard "String"

theorem listed (m : Method) : m.listed := by
  cases m with
  | units => exact StringPosition.listed 0 rfl
  | points => exact StringPosition.listed 1 rfl

def initial : World :=
  let h := StringCalls.initial
  let ctor := GeneratorMeta.fn 38 "String" 1
    [GeneratorMeta.link 13 false, GeneratorMeta.hidden "fromCharCode" (.object 36) true,
      GeneratorMeta.hidden "fromCodePoint" (.object 37) true]
  {h with nodes := h.nodes ++ [
    StringScripts.proto 0 [GeneratorMeta.hidden "String" (.object 35) true,
      GeneratorMeta.hidden "Symbol" (.object 39) true],
    ctor, GeneratorMeta.fn 38 "fromCharCode" 1, GeneratorMeta.fn 38 "fromCodePoint" 1,
    GeneratorMeta.fn 0 "" 0, GeneratorMeta.fn 38 "Symbol" 0]}

def ref (h : World) (i : ObjectId) (k : Key) (want : ObjectId) : Option World := do
  let (.normal (.object n),t) ← StringScripts.lookup h i k | none
  if n = want then some t else none

theorem referenced (ok : ref h i k want = some t) :
    Get getter h i k (.object i) 3 (.normal (.object want),t) := by
  obtain ⟨⟨c,u⟩,found,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal v =>
    cases v with
    | object n =>
      dsimp only at done
      split at done
      next same => cases same; cases done; exact StringScripts.lookup_iff.mp found
      next => cases done
    | _ => cases done
  | _ => cases done

def select (h : World) (m : Method) : Option World := do
  let t ← ref h 34 (key "String") 35
  ref t 35 (key m.name) m.id

def Selected (h : World) (m : Method) (t : World) :=
  m.listed ∧ ∃ u, Get getter h 34 (key "String") (.object 34) 3 (.normal (.object 35),u) ∧
    Get getter u 35 (key m.name) (.object 35) 3 (.normal (.object m.id),t)

theorem selected (ok : select h m = some t) : Selected h m t := by
  obtain ⟨u,first,second⟩ := Assign.bind_some_iff.mp ok
  exact ⟨listed m, u, referenced first, referenced second⟩

theorem installed (m : Method) : Selected initial m initial := by
  apply selected
  cases m <;> rfl

end JsProof.Test262.StringCodes
