import Test262StringBoundMatchTarget

/-! Require successful replacement and an actual fresh match array.
Index zero is fetched from that very array for strict string equality. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundMatch
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

structure Program where
  name : String
  source : Text
  expected : Text
  deriving Lean.ToExpr

def result (j : ObjectId) (want : Text) : Lookup := ⟨j,Assign.indexKey 0,text want⟩

def execute (p : Program) : Option World := do
  let (i,h) ← bind .matching p.name []
  let t ← assign h
  let q ← argument t p.name i p.source
  let (.normal (.object j),v) ← run t q | none
  guard ((result j p.expected).check v)
  return v

def Runs (p : Program) (v : World) :=
  ∃ i h t q j, Bound .matching p.name [] i h ∧ Entered h t ∧ Evaluated t p.name i p.source q ∧
    Called t global q (.normal (.object j),v) ∧
    (∀ thisValue, (frame .matching).invoke dispatch t thisValue [text q] =
      some (.normal (.object j),v)) ∧ (result j p.expected).Read v

theorem ran (ok : execute p = some v) : Runs p v := by
  obtain ⟨⟨i,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,branch,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next j u =>
    obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨i,h,t,q,j,bound made,entered branch,evaluated arg,(run_ok call).1,
      (run_ok call).2,Lookup.read (GeneratorMeta.guarded read)⟩
  next => cases rest

def check (p : Program) := (execute p).isSome
def Verified (p : Program) := ∃ v, Runs p v

theorem verified (ok : check p = true) : Verified p := by
  cases e : execute p with
  | some v => exact ⟨v,ran e⟩
  | none => rw [check,e] at ok; cases ok

end JsProof.Test262.StringBoundMatch
