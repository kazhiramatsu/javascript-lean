import Test262StringArrayIndexRealm

/-! Only the one-operand calls of Array.prototype.indexOf and
lastIndexOf occur here. Leaving fromIndex absent is significant
for backward search. Retain the full index trace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringArrayIndex
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open ArrayScripts (arrayProto arrayCtor functionProto lookup declare allocate isArray noCalls)
open SearchScripts (Realm V ops)
open ArraySearch (Method Request Searches answer)

inductive Direction where
  | first | last
  deriving Lean.ToExpr, DecidableEq

def Direction.fn : Direction → V
  | .first => .object forward
  | .last => .object backward

def Direction.key : Direction → Key
  | .first => PrimitiveHome.key "indexOf"
  | .last => PrimitiveHome.key "lastIndexOf"

def Direction.method : Direction → Method
  | .first => .indexOf
  | .last => .lastIndexOf

structure Test where
  direction : Direction
  needle : Text
  expected : Option Nat
  deriving Lean.ToExpr

def Test.request (q : Test) (i : ObjectId) : Request :=
  ⟨q.direction.method,.object i,text q.needle,none⟩

def Test.result (q : Test) := answer q.direction.method q.expected

def step (id : String) (h : Realm) (q : Test) := do
  let .object i ← ArrayScripts.lookup h id | none
  guard (isArray h i)
  let (.normal f,t) ← ops.get h i q.direction.key | none
  guard (decide (f = q.direction.fn))
  let (.normal v,u) ← ArraySearch.invoke ops t (q.request i) SearchScripts.budget | none
  guard (decide (v = q.result))
  return u

def Step (id : String) (h : Realm) (q : Test) (u : Realm) :=
  ∃ i t tr, ArrayScripts.lookup h id = some (.object i) ∧ isArray h i = true ∧
    Get noCalls h i q.direction.key (.object i) h.nodes.length (.normal q.direction.fn,t) ∧
    Searches ops t (q.request i) tr ∧ tr.keys.length ≤ SearchScripts.budget ∧
    (tr.result.map (answer q.direction.method),tr.heap) = (.normal q.result,u)

theorem stepped {id : String} (ok : step id h q = some u) : Step id h q u := by
  unfold step at ok
  obtain ⟨_,ref,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next i =>
    obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next f t =>
      obtain ⟨_,same,invoking⟩ := Assign.bind_some_iff.mp rest
      have eq : f = q.direction.fn := of_decide_eq_true (GeneratorMeta.guarded same)
      subst f
      obtain ⟨_,ran,verify⟩ := Assign.bind_some_iff.mp invoking
      split at verify
      next v next =>
        obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp verify
        have value : v = q.result := of_decide_eq_true (GeneratorMeta.guarded test)
        subst v
        cases done
        obtain ⟨tr,search,limit,result⟩ := ArraySearch.invoke_iff.mp ran
        exact ⟨i,t,tr,ref,GeneratorMeta.guarded valid,SearchScripts.ordinary_get.mp read,
          search,limit,result⟩
      next => cases verify
    next => cases rest
  next => cases rest

end JsProof.Test262.StringArrayIndex
