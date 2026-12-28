import Test262ArrayCopyOrderSetup

/-!
A getter can assign data slots and invoke a setter, or push to an
array. Indexed assignment here requires an existing property below the
length. Growth runs the separate generic push machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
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

open ArrayCopy (Call normal Produced range resolved method compare)

def select (id : ObjectId) : Table → Option Getter
  | [] => none
  | c::cs => if c.id = id then some c.code else select id cs

def save (h : Memory) (x : V) : Option Reply := do
  let t ← setValue h global storage x
  return (.normal .undef,t)

def setter (env : Table) : Calls State := fun id receiver args h =>
  match args with
  | [v] =>
    if receiver = .object source ∧ env.any (fun c => decide (c.setter = some id)) = true then
      (save h v).getD (ArrayCopy.unknown h)
    else ArrayCopy.unknown h
  | _ => ArrayCopy.unknown h

def write (env : Table) (h : Memory) (x : Change) : Option Memory := do
  let o ← h.node source
  let (len,_) ← Arrays.lengthOf o
  guard (decide (x.1 < len) && (o.own (indexKey x.1)).isSome)
  let (.normal true,t) ← Objects.set (setter env) h source (indexKey x.1)
    (.primitive x.2) (.object source) h.nodes.length | none
  return t

def append (h : Memory) (i : ObjectId) (d : Datum) : Option Memory := do
  guard (checkedField h i (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h (push i [.primitive d]) 2 | none
  return t

def Changed (env : Table) (h : Memory) (x : Change) (t : Memory) :=
  ∃ o n w, h.node source = some o ∧ Arrays.lengthOf o = some (n,w) ∧ x.1 < n ∧
    (o.own (indexKey x.1)).isSome = true ∧
    Set (setter env) h source (indexKey x.1) (.primitive x.2) (.object source)
        h.nodes.length (.normal true,t)

def Pushed (h : Memory) (i : ObjectId) (d : Datum) (t : Memory) :=
  Get IteratorCells.invoke h i (key "push") (.object i) h.nodes.length
    (.normal (.object pushId),h) ∧
  ∃ n v, ArrayUpdate.Executes IteratorMutate.edit h (push i [.primitive d]) (.normal v,t) n ∧ n ≤ 2

variable {h t : Memory} {x : Change} {i : ObjectId} {d : Datum} {env : Table}

theorem saved {v r} (ok : save h v = some (r,t)) :
    r = .normal .undef ∧ Set IteratorCells.invoke h global storage v (.object global)
      h.nodes.length (.normal true,t) := by
  obtain ⟨_,w,last⟩ := unpack ok
  cases last
  exact ⟨rfl,assigned w⟩

theorem changed_iff : write env h x = some t ↔ Changed env h x t := by
  constructor
  · intro ok
    obtain ⟨_,node,rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,length,rest⟩ := unpack rest
    obtain ⟨_,checks,rest⟩ := unpack rest
    obtain ⟨⟨result,_⟩,done,last⟩ := unpack rest
    obtain ⟨lt,present⟩ := Bool.and_eq_true_iff.mp (guarded checks)
    cases result with
    | normal success =>
      cases success <;> cases last
      exact ⟨_,_,_,node,length,of_decide_eq_true lt,present,set_iff.mpr done⟩
    | _ => cases last
  · rintro ⟨_,_,_,node,length,lt,present,done⟩
    exact repack node (repack length (repack (GeneratorMeta.entrust
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,present⟩)) (repack (set_iff.mp done) rfl)))

theorem pushed (ok : append h i d = some t) : Pushed h i d t := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,last⟩ := unpack rest
  cases status with
  | normal =>
    cases last
    obtain ⟨_,steps,limit⟩ := ArrayUpdate.invoke_iff.mp ran
    exact ⟨checked_get (guarded seen),_,_,steps,limit⟩
  | _ => cases last

theorem setter_call {id : Nat} (owns : env.any (fun c => decide (c.setter = some id)) = true)
    {v} (ran : save h v = some (.normal .undef,t)) :
    setter env id (.object source) [v] h = (.normal .undef,t) := by
  rw [setter,ite_eq_left ⟨rfl,owns⟩,ran]
  rfl
end JsProof.Test262.ArrayCopyOrder
