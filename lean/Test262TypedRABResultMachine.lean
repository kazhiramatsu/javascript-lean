import Test262TypedRABResultStore

/-!
The map destination exists before traversal. Its private
writes are kept in order. Filter keeps unconverted primitives in an
internal list, then constructs its result. No callback gets the result
object as a receiver or as an argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)

def callback (op : Operation) : IteratorStable.Query :=
  ⟨.fixed,op.method,op.handler,.captured []⟩

def invoke (op : Operation) (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  let (reply,t) ← (callback op).invoke (project h) arg
  return (reply,⟨t.nodes,⟨t.extra,h.extra.output⟩⟩)

def convert (big : Bool) (d : Datum) : Operation → Option (Objects.Completion Datum)
  | .mapping => TypedArrayWrite.scalar big d
  | .filtering => some (.normal d)

def emit (op : Operation) (big : Bool) (h : Memory) (i : Nat) (v : V) :
    Option (Outcome State Unit) := do
  guard (decide (i = h.extra.output.length))
  let .primitive d := v | none
  let .normal x ← convert big d op | none
  return (.normal (),{h with extra:={h.extra with output:=x::h.extra.output}})

def plan (op : Operation) (r : Region) (s : Buffer) (big : Bool) (n : Nat) : Plan State :=
  ⟨⟨fun _ => atIndex big r s,invoke op,emit op big⟩,op.method,owner,callbackId,none,n,sink⟩

def inputs (t : Trail State) := t.heap.extra.source.logRev.reverse
def result (t : Trail State) := t.heap.extra.output.reverse

def mapped : List Datum → List Datum → Bool
  | [],[] => true
  | d::ds,x::xs => decide (IteratorStable.increment d = some x) && mapped ds xs
  | _,_ => false

def agrees (op : Operation) (n : Nat) (xs : List Datum) (t : Trail State) :=
  match op with
  | .mapping => decide ((inputs t).length = n ∧ (result t).length = n ∧
      IteratorStable.numbers (inputs t) = some xs) && mapped (inputs t) (result t)
  | .filtering => decide ((result t).length ≤ n ∧ IteratorStable.numbers (result t) = some xs)

def post (op : Operation) (big : Bool) (n : Nat) (xs : List Datum) (t : Trail State) :=
  decide (t.result = .normal (.object sink) ∧ t.events.length = n) &&
    ((result t).all (cell big) && agrees op n xs t)

def run (vs : Views) (s : Buffer) (big : Bool) (q : Query) :=
  let r := vs.get q.view
  match r.length s.size,q.expected with
  | none,none => true
  | some n,some xs => ((plan q.op r s big n).run initial).any (post q.op big n xs)
  | _,_ => false

def test (ds : List Operation) (vs : Views) (s : Buffer) (q : Query) :=
  decide (ds = [q.op]) && run vs s false q && run vs s true q

variable {op : Operation} {h : Memory} {arg : Invocation} {big : Bool}

theorem invoked {t} (ok : invoke op h arg = some t) :
    arg.callback = .object callbackId ∧ arg.thisArg = .undef ∧
    ∃ v index, IteratorStable.input false arg.args = some (v,index) ∧
      op.handler.result (project h) v index = some (t.1,project t.2) ∧
      t.2.extra.output = h.extra.output := by
  obtain ⟨⟨_,_⟩,hit,eq⟩ := unpack ok
  cases eq
  obtain ⟨id,receiver,v,index,input,reply⟩ := IteratorStable.invoked hit
  have nofold : (callback op).method.folds = false := by cases op <;> rfl
  rw [nofold] at input
  exact ⟨id,receiver,v,index,input,reply,rfl⟩

theorem gathered {v index t} (ok : Handler.gather.result (project h) v index = some t) :
    index = ArrayFrom.index h.extra.source.logRev.length ∧
    ∃ x, IteratorStable.increment v = some x ∧
      t = (.normal (.primitive x),IteratorStable.append (project h) v) :=
  IteratorStable.mapped ok

theorem emitted_cell {i v t} (ok : emit op big h i v = some t) :
    i = h.extra.output.length ∧ ∃ d x, v = .primitive d ∧
    convert big d op = some (.normal x) ∧
    t = (.normal (),{h with extra:={h.extra with output:=x::h.extra.output}}) := by
  obtain ⟨_,checked,rest⟩ := unpack ok
  refine ⟨of_decide_eq_true (guarded checked),?_⟩
  cases v with
  | primitive d =>
    obtain ⟨y,hit,eq⟩ := unpack rest
    cases y with
    | normal x => cases eq; exact ⟨d,x,rfl,hit,rfl⟩
    | _ => cases eq
  | _ => cases rest

theorem mapped_read {ds xs : List Datum} (ok : mapped ds xs = true)
    {i : Nat} {x : Datum} (hit : ByteConversions.atIndex ds i = some x) :
    ∃ y, IteratorStable.increment x = some y ∧ ByteConversions.atIndex xs i = some y := by
  induction ds generalizing i xs with
  | nil => cases hit
  | cons d ds ih =>
    cases xs with
    | nil => cases ok
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases i with
      | zero => cases hit; exact ⟨y,of_decide_eq_true head,rfl⟩
      | succ i => exact ih (i:=i) tail hit
end JsProof.Test262.TypedRABResult
