import Test262StringBoundSplitBind

/-! Evaluate the closed literal before reading the live limit
binding. The limit's conversion belongs to the target call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

def arguments (p : Program) (f : Frame) : Option Text := do
  let q ← argument f.heap p.names.methodId f.wrapper p.source
  guard ((binding p.names.limit f.limit).check f.heap)
  return q

def EvaluatedArguments (p : Program) (f : Frame) (q : Text) :=
  Evaluated f.heap p.names.methodId f.wrapper p.source q ∧
    (binding p.names.limit f.limit).Read f.heap

theorem arguments_ok (ok : arguments p f = some q) : EvaluatedArguments p f q := by
  obtain ⟨s,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,second,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨evaluated first,Lookup.read (GeneratorMeta.guarded second)⟩

end JsProof.Test262.StringBoundSplit
