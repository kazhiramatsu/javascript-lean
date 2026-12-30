import Test262OperatorBoxesDynamicStore

/-!
The result of each isolated allocation is consumed by a single logical negation. The only identity crossing that boundary is the fresh object's own identity, and no property of that object is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxesDynamic
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V)
open Dates.CallNow (Reading)
open Test262.DynamicFunction (Host Builder Trace)

inductive Request where
  | builtin (op : BinaryScript.Builtin) (arg : Option V)
  | array
  | date (epoch : Bool)
  | function
  deriving Repr, Lean.ToExpr

def allocated : Option (V × BinaryScript.World) → Option ObjectId
  | some (.object i,_) => some i
  | _ => none

theorem allocated_iff {input i} : allocated input = some i ↔
    ∃ h, input = some (.object i,h) := by
  constructor
  · cases input with
    | none => intro no; cases no
    | some p =>
      obtain ⟨v,h⟩ := p
      cases v <;> intro e <;> cases e
      exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩; rfl

def construct (host : Host) (clock : Reading) : Request → Option ObjectId
  | .builtin op arg => allocated (OperatorBoxes.normal
      (BinaryScript.invoke true op arg OperatorBoxes.initial))
  | .array => allocated (OperatorBoxes.makeArray OperatorBoxes.initial [])
  | .date epoch => do
    let (i,_) ← (made clock epoch).slot (.object dates.heap.nodes.length)
    pure i
  | .function => do
    let (.created f,_) ← Test262.DynamicFunction.construct host before builder | none
    let _ ← (Test262.DynamicFunction.install f).node Test262.DynamicFunction.dynamicId
    pure Test262.DynamicFunction.dynamicId

inductive Built (host : Host) (clock : Reading) : Request → ObjectId → Prop where
  | builtin :
      BinaryScript.invoke true op arg OperatorBoxes.initial = some (.ok (.object i),h) →
      Built host clock (.builtin op arg) i
  | array : OperatorBoxes.Distributed OperatorBoxes.initial [] (.object i) h →
      Built host clock .array i
  | date : (made clock epoch).internal dates.heap.nodes.length = some (stamp clock epoch) →
      (stamp clock epoch).Valid →
      Built host clock (.date epoch) dates.heap.nodes.length
  | function : host source = true →
      Test262.DynamicFunction.Created before builder (.created code) before →
      (Test262.DynamicFunction.install code).node Test262.DynamicFunction.dynamicId =
        some (Test262.DynamicFunction.dynamicNode code) →
      Built host clock .function Test262.DynamicFunction.dynamicId

theorem construct_iff {host clock req i} : construct host clock req = some i ↔
    Built host clock req i := by
  constructor
  · intro ok
    cases req with
    | builtin op arg =>
      obtain ⟨h,e⟩ := allocated_iff.mp ok
      exact .builtin (OperatorBoxes.normal_iff.mp e)
    | array =>
      rw [construct] at ok
      obtain ⟨h,e⟩ := allocated_iff.mp ok
      exact .array (OperatorBoxes.made_iff.mp e)
    | date epoch =>
      change some dates.heap.nodes.length = some i at ok
      cases ok
      exact .date (fresh clock epoch).2.2.1 (fresh clock epoch).2.2.2.2
    | function =>
      cases yes : host source with
      | false => rw [construct,blocked yes] at ok; cases ok
      | true =>
        rw [construct,permitted yes] at ok
        change some Test262.DynamicFunction.dynamicId = some i at ok
        cases ok
        exact .function yes created.1 created.2
  · intro pr
    cases pr with
    | builtin e => exact allocated_iff.mpr ⟨_,OperatorBoxes.normal_iff.mpr e⟩
    | array e => rw [construct]; exact allocated_iff.mpr ⟨_,OperatorBoxes.made_iff.mpr e⟩
    | date => rfl
    | function yes _ _ => rw [construct,permitted yes]; rfl

theorem uniform {host : Host} (granted : host source = true) (clock : Reading) (req : Request) :
    construct host clock req = construct allow zero req := by
  cases req with
  | function => rw [construct,construct,permitted granted,permitted (host := allow) rfl]
  | _ => rfl

theorem deny {host : Host} (no : host source = false) (clock : Reading) :
    construct host clock .function = none := by rw [construct,blocked no]; rfl

end JsProof.Test262.OperatorBoxesDynamic
