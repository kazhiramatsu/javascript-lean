import Test262ArrayDeleteRealm

/-!
The callback consumes the captured argument even if its own actions
delete the current slot. Selected keys are deleted in source order.
An omitted else branch on the counter test does not skip the increment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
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
def compare (op : Relation) (x y : Number) :=
  match op with
  | .greater => x.gt y
  | .less => x.lt y
  | .equal => x.strictEqual y

def enabled (h : Memory) : Action → Option Bool
  | .count (some n) => do
    let .primitive (.number x) ← Indexed.read h global countKey | none
    return x.strictEqual (.ofNat n)
  | _ => some true

def effects (h : Memory) (cb : Handler) : Option Memory := do
  if ← enabled h cb.action then remove h cb.keys else some h

def answer (h : Memory) (args : List V) : Action → Option Reply
  | .empty => some (.normal .undef,h)
  | .choose op n yes no => do
    let [.primitive (.number v),_,_] := args | none
    return (.normal (.primitive (if compare op v (.ofNat n) then yes else no)),h)
  | .add => do
    let [prev,cur,_,_] := args | none
    return (.normal (← ObjectBox.plus prev cur),h)
  | .current => do
    let [_,cur,_,_] := args | none
    return (.normal cur,(← IteratorMutate.increment h global countKey).2)
  | .count _ => do return (.normal .undef,(← IteratorMutate.increment h global countKey).2)

def invoke (cb : Handler) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  answer (← effects h cb) fn.args cb.action

def ops (p : Program) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with
    invoke := invoke p.body
    allocate := ArraySpecies.create IteratorMutate.species}

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,none⟩

variable {p : Program} {h t : Memory} {tr : Trail State} {cb : Handler} {out : Reply}
  {fn : Invocation} {prev cur idx obj : V} {n : Nat}

theorem checked_count (ok : enabled h (.count (some n)) = some b) :
    ∃ x, Get IteratorCells.invoke h global countKey (.object global)
      h.nodes.length (.normal (.primitive (.number x)),h) ∧ x.strictEqual (.ofNat n) = b := by
  obtain ⟨v,hit,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number x =>
      cases rest
      exact ⟨_,Indexed.get_data hit _,rfl⟩
    | _ => cases rest
  | _ => cases rest

theorem invoke_order (ok : invoke cb h fn = some out) :
    fn.callback = .object mapFn ∧ ∃ t,
      ((enabled h cb.action = some true ∧ Removed h cb.keys t) ∨
        (enabled h cb.action = some false ∧ t = h)) ∧ answer t fn.args cb.action = some out := by
  obtain ⟨_,id,rest⟩ := unpack ok
  obtain ⟨u,del,after⟩ := unpack rest
  refine ⟨of_decide_eq_true (guarded id),u,?_,after⟩
  obtain ⟨b,on,done⟩ := unpack del
  cases b with
  | false => cases done; exact .inr ⟨on,rfl⟩
  | true => exact .inl ⟨on,remove_iff.mp done⟩

theorem returns_sum (ok : answer h [prev,cur,idx,obj] .add = some out) :
    ∃ v, ObjectBox.plus prev cur = some v ∧ out = (.normal v,h) := by
  obtain ⟨v,hit,rest⟩ := unpack ok
  cases rest
  exact ⟨v,hit,rfl⟩

theorem returns_current (ok : answer h [prev,cur,idx,obj] .current = some out) :
    out.1 = .normal cur ∧ ∃ k, IteratorMutate.increment h global countKey = some (k,out.2) := by
  obtain ⟨⟨_,_⟩,inc,rest⟩ := unpack ok
  cases rest
  exact ⟨rfl,_,inc⟩

theorem event_body {ev} (run : ArrayCallback.Executes (ops p) h (request p) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    ∃ prior result, invoke p.body prior fn = some result := by
  cases run with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,ran⟩
end JsProof.Test262.ArrayDelete
