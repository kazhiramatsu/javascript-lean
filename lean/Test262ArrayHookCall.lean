import Test262ArrayHookBody

/-!
Use ordinary Get and Set with the original receiver. The supported
index write must invoke an inherited setter. The length write is
restricted to a known, read-only own descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

def Program.values (p : Program) := p.args.map Value.primitive

def Program.calls (p : Program) : Calls State := fun fn self args h =>
  if fn = control ∧ self = .object source ∧ args = p.values then
    match p.body h with
    | some t => (.normal .undef,t)
    | none => ArrayCopy.unknown h
  else ArrayCopy.unknown h

def descriptor : Acquire → Descriptor
  | .getter => .accessor (some control) none false false
  | .setter => .accessor none (some control) false false

def inherited (h : Memory) (hook : Acquire) :=
  decide (search h source (indexKey 0) h.nodes.length =
    some (some ⟨arrayProto,descriptor hook⟩))

def blocked (p : Program) (h : Memory) :=
  decide (search h source lengthKey h.nodes.length =
    some (some ⟨source,Arrays.lengthDesc (startLength p.singleton) false⟩))

def Program.put (p : Program) (h : Memory) (i : ObjectId) (k : Key) (v : V) :
    Option (Outcome State Unit) := do
  guard (decide (i = source))
  guard (if k = lengthKey then blocked p h else decide (k = indexKey 0) && inherited h .setter)
  (Objects.set p.calls h i k v (.object i) h.nodes.length).map ArrayBorrow.requireOK

def Program.ops (p : Program) : ArrayEdit.Ops State :=
  { ArrayBorrow.ops.edit with
    base := ArraySearch.ordinary p.calls ArrayBorrow.box (ArrayCopy.convert .plain)
    put := p.put }

variable {p : Program} {h t : Memory} {fn : ObjectId} {args : List V} {self v : V}

theorem invoked (ok : p.calls fn self args h = (.normal v,t)) :
    fn = control ∧ self = .object source ∧ args = p.values ∧ v = .undef ∧ Body p h t := by
  rw [Program.calls] at ok
  split at ok
  next dispatch =>
    cases hit : p.body h with
    | none => rw [hit] at ok;cases ok
    | some =>
      rw [hit] at ok
      cases ok
      exact ⟨dispatch.1,dispatch.2.1,dispatch.2.2,rfl,body hit⟩
  next => cases ok

theorem saw_getter (atZero : inherited h .getter = true)
    (ok : p.ops.base.get h source (indexKey 0) = some (.normal v,t)) :
    Get p.calls h source (indexKey 0) (.object source) h.nodes.length (.normal v,t) ∧
    [] = p.values ∧ v = .undef ∧ Body p h t := by
  change Objects.get p.calls h source (indexKey 0) (.object source) h.nodes.length = _ at ok
  refine ⟨get_iff.mpr ok,?_⟩
  rw [Objects.get,of_decide_eq_true atZero] at ok
  have hit : p.calls control (.object source) [] h = (.normal v,t) := Option.some.inj ok
  exact (invoked hit).2.2

theorem saw_setter (atZero : inherited h .setter = true)
    (ok : p.ops.put h source (indexKey 0) v = some (.normal (),t)) :
    Set p.calls h source (indexKey 0) v (.object source) h.nodes.length (.normal true,t) ∧
    [v] = p.values ∧ Body p h t := by
  change Program.put _ _ _ _ _ = _ at ok
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨r,step,done⟩ := Assign.map_some rest
  rw [Objects.set,of_decide_eq_true atZero] at step
  change some (Outcome.map (fun _ => true) (p.calls control (.object source) [v] h)) = _ at step
  cases called : p.calls control (.object source) [v] h with
  | mk status u =>
    rw [called] at step
    cases step
    cases status with
    | normal =>
      cases done
      have dispatch := (invoked called).2.2
      refine ⟨set_iff.mpr ?_,dispatch.1,dispatch.2.2⟩
      rw [Objects.set,of_decide_eq_true atZero]
      change some (Outcome.map (fun _ => true) (p.calls control (.object source) [v] h)) = _
      rw [called]
      rfl
    | _ => cases done

theorem refused (ok : p.ops.put h source lengthKey v = some (.typeError,t)) :
    t = h ∧ Set p.calls h source lengthKey v (.object source) h.nodes.length (.normal false,h) := by
  change Program.put _ _ _ _ _ = _ at ok
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,valid,rest⟩ := unpack rest
  have lock : blocked p h = true := guarded valid
  obtain ⟨_,step,done⟩ := Assign.map_some rest
  rw [Objects.set,of_decide_eq_true lock] at step
  cases step
  cases done
  exact ⟨rfl,_,search_iff.mpr (of_decide_eq_true lock),.readonly⟩
end JsProof.Test262.ArrayHook
