import Test262ArrayRangeAbruptUpdate

/-!
Do not mistake a failed setup for the expected failure inside the
operation. Check work before building a script and retain its derivation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

def run (o : ArrayRange.Ops State) (h : Memory) (r : ArrayRange.Request) (work : Nat) :
    Option Reply := do
  let (.normal plan,u) ← ArrayRange.prepare o h r | none
  guard (decide (plan.work = work))
  let out ← ArrayRange.perform o u plan.script
  return Outcome.map (fun _ => plan.answer) out

def Steps (o : ArrayRange.Ops State) (h : Memory) (r : ArrayRange.Request) (work : Nat)
    (out : Reply) :=
  ∃ plan u result, ArrayRange.prepare o h r = some (.normal plan,u) ∧
    plan.script.length = work ∧ ArrayRange.Steps o u plan.script result ∧
    Outcome.map (fun _ => plan.answer) result = out

theorem ran {o h r n out} (ok : run o h r n = some out) : Steps o h r n out := by
  obtain ⟨⟨status,u⟩,prepared,rest⟩ := unpack ok
  cases status with
  | normal plan =>
    obtain ⟨_,valid,rest⟩ := unpack rest
    obtain ⟨result,checked,eq⟩ := unpack rest
    exact ⟨plan,u,result,prepared,(ArrayRange.work_exact plan).trans
      (of_decide_eq_true (guarded valid)),ArrayRange.perform_iff.mp checked,Option.some.inj eq⟩
  | _ => cases rest

theorem executed {o h r n out} (ok : Steps o h r n out) : ArrayRange.Executes o h r out n := by
  obtain ⟨_,_,_,ready,rfl,steps,rfl⟩ := ok
  exact .ready ready steps

theorem linked {o h r n out} (ok : Steps o h r n out) :
    ArrayRange.invoke o h r n = some out := ArrayRange.invoke_iff.mpr ⟨_,executed ok,Nat.le_refl n⟩

def Error.accept (x : Error) (out : Reply) :=
  !out.2.extra.bad && match x,out.1 with
  | .builtin,.typeError => true
  | .user,.throwValue e => freshError out.2 e ArrayCopy.testProto
  | _,_ => false

def Error.Observed (x : Error) (out : Reply) := out.2.extra.bad = false ∧
  match x,out.1 with
  | .builtin,.typeError => True
  | .user,.throwValue e => freshError out.2 e ArrayCopy.testProto = true
  | _,_ => False

theorem observed {x : Error} {out} (ok : x.accept out = true) : x.Observed out := by
  obtain ⟨valid,status⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨by simpa only [Bool.not_eq_true'] using valid,?_⟩
  cases x <;> cases v : out.1 <;> rw [v] at status <;> first | exact status | trivial | cases status

def copy (r : Receiver) (target start : Nat) : ArrayRange.Request :=
  ⟨.copyWithin,.object r.id,[num target,num start]⟩

def fill (r : Receiver) : ArrayRange.Request :=
  ⟨.fill,.object r.id,[]⟩

def operate (h : Memory) (r : Receiver) (name : String) (id : Nat) (request : ArrayRange.Request)
    (expected : Error) : Option Reply := do
  let t ← install (h.setNode source r.target) r.effect
  guard (ArrayEdge.resolved t name id)
  let out ← run (ops r.effect) t request 1
  guard (expected.accept out)
  return out

def Completed (h : Memory) (r : Receiver) (name : String) (id : Nat)
    (request : ArrayRange.Request) (expected : Error) (out : Reply) :=
  ∃ t, Installed (h.setNode source r.target) r.effect t ∧
    ArrayEdge.resolved t name id = true ∧
    Steps (ops r.effect) t request 1 out ∧ expected.Observed out

theorem completed {h r name id request err out}
    (ok : operate h r name id request err = some out) :
    Completed h r name id request err out := by
  obtain ⟨_,made,rest⟩ := unpack ok
  obtain ⟨_,test,rest⟩ := unpack rest
  obtain ⟨_,moved,rest⟩ := unpack rest
  obtain ⟨_,seen,eq⟩ := unpack rest
  cases eq
  exact ⟨_,installed made,guarded test,ran moved,observed (guarded seen)⟩
end JsProof.Test262.ArrayRangeAbrupt
