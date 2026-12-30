import Test262StringBoundSplitObserve

/-! Successful execution includes successful binding and limit creation,
the successful write inside try, the taken if branch, the complete
initializer of each var and every assertion. -/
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

def execute (p : Program) : Option World := do
  let f ← start p
  let q ← arguments p f
  let (.normal (.object j),u) ← invoke f q | none
  let v ← place u (key p.names.result) (.object j)
  guard (observe v p j)
  return v

def Runs (p : Program) (v : World) :=
  ∃ f q j u, Started p f ∧ EvaluatedArguments p f q ∧ Invoked f q j u ∧
    (∀ strict, Placed strict u (key p.names.result) (.object j) v) ∧ Observed v p j

theorem ran (ok : execute p = some v) : Runs p v := by
  obtain ⟨f,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next j u =>
    obtain ⟨w,store,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨f,q,j,u,started made,arguments_ok args,invoked call,fun strict => placed store strict,
      observed (GeneratorMeta.guarded read)⟩
  next => cases rest

def check (p : Program) := (execute p).isSome
def Verified (p : Program) := ∃ v, Runs p v

theorem verified (ok : check p = true) : Verified p := by
  cases e : execute p with
  | some v => exact ⟨v,ran e⟩
  | none => rw [check,e] at ok; cases ok

end JsProof.Test262.StringBoundSplit
