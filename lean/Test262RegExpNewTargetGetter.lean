import Test262RegExpNewTargetArgs

/-! The getter writes the observed variable before evaluating
RegExp.prototype. Its receiver is the bound newTarget. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)
open RegExpConstructor (protoKey)

def effect (p : Program) (h : World) : Option World := do
  let u ← place h p.signal (flagValue p.assigned)
  guard (resolve u protoPath)
  return u

def reader (p : Program) (x : Site) : Calls State := fun fn receiver args h =>
  if fn = x.hook ∧ receiver = .object x.bound ∧ args = [] then
    match effect p h with
    | some u => (.normal (.object StringFlags.prototype),u)
    | none => (.typeError,h)
  else getter fn receiver args h

def desc (x : Site) : Found := ⟨x.bound,accessor x.hook⟩

def peek (p : Program) (x : Site) (h : World) : Option World := do
  guard (decide (Objects.search h x.bound protoKey 3 = some (some (desc x))))
  effect p h

def Observed (p : Program) (x : Site) (h u : World) :=
  Search h x.bound protoKey 3 (some (desc x)) ∧
    Placed h p.signal (flagValue p.assigned) u ∧ Resolved u protoPath ∧
    Get (reader p x) h x.bound protoKey (.object x.bound) 3
      (.normal (.object StringFlags.prototype),u)

theorem observed (ok : peek p x h = some u) : Observed p x h u := by
  obtain ⟨_,check,action⟩ := Assign.bind_some_iff.mp ok
  have search := search_iff.mpr (of_decide_eq_true (GeneratorMeta.guarded check))
  have called : reader p x x.hook (.object x.bound) [] h =
      (.normal (.object StringFlags.prototype),u) := by
    rw [reader,ite_eq_left ⟨rfl,rfl,rfl⟩,action]
  obtain ⟨t,a,b⟩ := Assign.bind_some_iff.mp action
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  cases d
  exact ⟨search,placed a,resolved (GeneratorMeta.guarded c),_,search,read_iff.mpr called⟩

end JsProof.Test262.RegExpNewTarget
