import Test262ArrayCutCalls

/-!
A splice on these plain receivers first initializes the fresh result's
length. The no-argument call still sets the receiver's length. Insertion
may create an own element before the final write is rejected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def script (target size : Nat) (items : List V) : ArrayEdit.Plan :=
  ⟨.splice,source,target,size,0,0,items⟩

def splice (args : List V) : ArrayEdit.Request := ⟨.splice,.object source,args⟩
def request (args : List V) : ArrayUpdate.Request := ⟨.cut .splice,.object source,args⟩

theorem empty_script (i n : Nat) :
    (script i n []).script = [.resize i 0,.resize source n] := rfl

theorem insert_script (i : Nat) (v : V) :
    (script i 0 [v]).script = [.resize i 0,.put source 0 v,.resize source 1] := rfl

def Insert.args (c : Insert) := [num c.start,num c.count,Value.primitive c.value]
def firstHeap := initial getterOnly plain

def Insert.run (c : Insert) : Option Memory := do
  guard (checkedField firstHeap source spliceKey (.object spliceId))
  let (.normal p,t) ← ArrayEdit.prepare (ops first) firstHeap (splice c.args) | none
  guard (decide (p = script p.target 0 [.primitive c.value]))
  let (.normal (),a) ← (ops first).put t p.target lengthKey (num 0) | none
  let (.normal (),b) ← (ops first).put a source (indexKey 0) (.primitive c.value) | none
  let (.typeError,u) ← (ops first).put b source lengthKey (num 1) | none
  guard (!u.extra.bad && checkedField u source (indexKey 0) (.primitive c.value))
  return u

def Insert.Failed (c : Insert) (u : Memory) :=
  Get IteratorCells.invoke firstHeap source spliceKey (.object source) firstHeap.nodes.length
    (.normal (.object spliceId),firstHeap) ∧
  ArrayUpdate.Executes (ops first) firstHeap (request c.args) (.typeError,u) 3 ∧
  Get IteratorCells.invoke u source (indexKey 0) (.object source) u.nodes.length
    (.normal (.primitive c.value),u) ∧ u.extra.bad = false

theorem inserted {c : Insert} {u} (ok : c.run = some u) : c.Failed u := by
  obtain ⟨_,method,rest⟩ := unpack ok
  obtain ⟨⟨status,t⟩,prepared,rest⟩ := unpack rest
  cases status with
  | normal p =>
    obtain ⟨_,checked,rest⟩ := unpack rest
    have shape : p = script p.target 0 [.primitive c.value] := of_decide_eq_true (guarded checked)
    obtain ⟨⟨result,a⟩,initialized,rest⟩ := unpack rest
    cases result with
    | normal x =>
      cases x
      obtain ⟨⟨result,b⟩,put,rest⟩ := unpack rest
      cases result with
      | normal x =>
        cases x
        obtain ⟨⟨result,_⟩,denied,rest⟩ := unpack rest
        cases result with
        | typeError =>
          obtain ⟨_,tests,eq⟩ := unpack rest
          cases eq
          obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp (guarded tests)
          refine ⟨checked_get (guarded method),?_,checked_get seen,
            by simpa only [Bool.not_eq_true'] using valid⟩
          rw [shape] at prepared
          have steps : ArrayEdit.Steps (ops first) t (script p.target 0 [.primitive c.value]).script
              ⟨.typeError,u,(script p.target 0 [.primitive c.value]).script⟩ := by
            rw [insert_script]
            exact .more (a:=.resize p.target 0) initialized
              (.more (a:=.put source 0 (.primitive c.value)) put
                (.typeError (a:=.resize source 1) denied))
          exact .ready (ArrayUpdate.cut_setup.mpr prepared) steps
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.ArrayCut
