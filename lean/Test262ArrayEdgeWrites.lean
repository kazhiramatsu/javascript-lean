import Test262ArrayEdgeSetup

/-!
Put and delete act on the ordinary receiver. The built-in strict
write raises TypeError on refusal in both Script modes. A rejected
assignment preserves the entire state just before that assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def put (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (decide (i = source))
  let (.normal success,t) ← Objects.set IteratorCells.invoke h i k v (.object i)
    h.nodes.length | none
  return (if success then .normal () else .typeError,t)

def editOps : ArrayEdit.Ops State :=
  {IteratorMutate.edit with put:=put,allocate:=fun _ _ _ => none,create:=fun _ _ _ _ => none}

def rangeOps : ArrayRange.Ops State :=
  ⟨editOps,fun _ _ => none,ArrayPrepare.exception ArrayPrepare.rangeProto⟩

def Expect.check (h : Memory) : Expect → Bool
  | .same (i,v) => checkedField h source (indexKey i) (.primitive v)
  | .identity k => checkedField h source (indexKey k) (.object expected)
  | .present k yes =>
    match search h source (indexKey k) h.nodes.length with
    | none => false
    | some hit => decide (hit.isSome = yes)

def Edit.begin (e : Edit) (h : Memory) :=
  checkedField h source lengthKey (num e.size) && decide (e.size ≤ limit) &&
    match e.range with
    | some .fill => resolved h "fill" fillId
    | some .copyWithin => resolved h "copyWithin" copyId
    | none => resolved h "push" pushId && decide (e.size+e.args.length ≤ limit)
    | _ => false

def push (id : ObjectId) (xs : List V) : ArrayUpdate.Request := ⟨.ends .push,.object id,xs⟩

def Edit.execute (e : Edit) (h : Memory) : Option Reply :=
  match e.range with
  | some m => ArrayRange.invoke rangeOps h ⟨m,.object source,e.args⟩ 16
  | none => ArrayUpdate.invoke editOps h (push source e.args) 16

def Edit.accepts (e : Edit) (r : Reply) : Bool :=
  !r.2.extra.bad && (e.goals.all (Expect.check r.2) &&
    match e.range with
    | some _ => decide (r.1 = .normal (.object source))
    | none => decide (r.1 = .typeError))

variable {h t : Memory} {k : Key} {v : V} {i : Nat} {e : Edit} {out : Reply}

theorem refused (ok : put h source k v = some (.typeError,t)) :
    Set IteratorCells.invoke h source k v (.object source) h.nodes.length (.normal false,t) ∧
      t = h := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨completion,_⟩,wrote,last⟩ := unpack rest
  cases completion with
  | normal b =>
    cases b <;> cases last
    exact ⟨set_iff.mpr wrote,(set_iff.mpr wrote).reject_preserves⟩
  | _ => cases last

theorem absence (ok : Expect.check h (.present i false) = true) :
    Search h source (indexKey i) h.nodes.length none := by
  rw [Expect.check] at ok
  cases hit : search h source (indexKey i) h.nodes.length with
  | none => rw [hit] at ok;cases ok
  | some answer =>
    rw [hit] at ok
    cases answer
    · exact search_iff.mpr hit
    · cases ok

theorem assertions (ok : e.accepts out = true) :
    ∀ g ∈ e.goals, g.check out.2 = true := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  exact (Values.checked_all _ _).mp all
end JsProof.Test262.ArrayEdge
