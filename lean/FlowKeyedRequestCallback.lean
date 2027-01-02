import FlowKeyedRequestStore

/-!
A nested send can itself complete abruptly. A successful mutation
precedes the explicit return or throw. Counters resolve their binding
at invocation time and update it before the new error is allocated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


def thrown : Plan Reply :=
  .read fun s =>
    let (i,h) := s.data.heap.allocate KeyedTable.object
    .write {s with data := {s.data with heap := h},raised := some i} (.done (.throwValue (.object i)))

def finish : End → Plan Reply
  | .emit d => .done (.normal (.primitive d))
  | .raises => thrown

theorem finish_eq (action : End) (s : KeyedRequest.State) :
    effect (finish action) s = some (KeyedRequest.finish s action) := by
  cases action <;> rfl

def send (x : String) (c : KeyedTable.Call) : Plan Reply :=
  .read fun s =>
  fetch (KeyedTable.bound s.data x) fun i =>
    data.lift id (KeyedTableComposition.send i c)

theorem send_eq (x : String) (c : KeyedTable.Call) (s : KeyedRequest.State) :
    effect (send x c) s = (do
      let i ← KeyedTable.bound s.data x
      let (r,t) ← KeyedTable.call s.data i c
      return (r,{s with data := t})) := by
  rw [send,effect]
  apply lookup_eq;intro i
  rw [lift_eq,KeyedTableComposition.send_eq]
  change (KeyedTable.call s.data i c).map _ = _
  cases KeyedTable.call s.data i c <;> rfl

def changed (w : Write) (action : End) : Plan Reply :=
  (send w.owner (KeyedRequest.write w)).bind fun
    | .normal _ => finish action
    | .typeError => .done .typeError
    | .throwValue v => .done (.throwValue v)

theorem changed_eq (w : Write) (action : End) (s : KeyedRequest.State) :
    effect (changed w action) s = KeyedRequest.changed s w action := by
  rw [changed,Flow.Linear.sequence,send_eq,KeyedRequest.changed,mutate]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal => exact finish_eq ..
  | _ => rfl

theorem mutation_first {w : Write}
    (ran : Trace (send w.owner (KeyedRequest.write w)) s (.normal v) t) :
    Trace (changed w .raises) s (KeyedRequest.raise t).1 (KeyedRequest.raise t).2 := by
  rw [Trace,trace_iff,changed_eq]
  exact mutates_before_throw (by rw [Trace,trace_iff,send_eq] at ran;exact ran)

def count (x : String) (delta : Number) : Plan Reply :=
  .read fun s =>
  fetch (ObjectBox.lookup s.data.heap x) fun
    | .primitive (.number n) =>
      fetch (Compound.BinaryArithmetic.sum n delta) fun result =>
        (put x (.primitive (.number result))).bind fun _ => thrown
    | _ => .blocked "expected numeric counter"

theorem count_eq (x : String) (delta : Number) (s : KeyedRequest.State) :
    effect (count x delta) s = countThrow s x delta := by
  rw [count,effect,countThrow]
  apply lookup_eq;intro value
  cases value with
  | primitive d =>
    cases d with
    | number n =>
      apply lookup_eq;intro a
      rw [Flow.Linear.resume,put_eq];rfl
    | _ => rfl
  | _ => rfl

def probe (self : V) (args : List V) (a n : Datum) (x : Leaf) : Plan Reply :=
  insist (decide (self = .primitive a)) <|
  insist (decide (num args.length = Value.primitive n)) <|
    (leaf x).bind fun v =>
      insist (decide (ClassDefault.argument args = v)) (.done (.normal .undef))

theorem probe_eq (s : KeyedRequest.State) (self : V) (args : List V) (a n : Datum) (x : Leaf) :
    effect (probe self args a n x) s = KeyedRequest.probe s self args a n x := by
  rw [probe,Flow.Linear.test,KeyedRequest.probe]
  apply continue_eq;intro _
  rw [Flow.Linear.test]
  apply continue_eq;intro _
  rw [Flow.Linear.sequence,leaf_eq]
  apply continue_eq;rintro ⟨v,t⟩
  dsimp only
  rw [Flow.Linear.test];rfl

end JsProof.Test262.KeyedRequestComposition
