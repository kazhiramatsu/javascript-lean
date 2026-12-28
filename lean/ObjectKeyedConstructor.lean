import ObjectKeyedConsume
import ObjectAssignmentClose
import ObjectToDescriptor

/-!
Common constructor loop after successful OrdinaryCreateFromConstructor
and slot initialization. The input is absent, nullish or an object.
Split IteratorStepValue from entry access. Only errors after obtaining
an item must close the iterator. Preserve the originating operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Constructor
open Assignment.Closing (Hooks)
open Assign (indexKey)

structure Context where
  self : ObjectId
  kind : Kind
  symbol : SymbolId
  deriving Repr, Lean.ToExpr

def Context.adder (ctx : Context) :=
  if ctx.kind.paired then Key.string [115,101,116] else Key.string [97,100,100]

def nextKey := Key.string [110,101,120,116]
def doneKey := Key.string [100,111,110,101]
def valueKey := Key.string [118,97,108,117,101]

inductive Origin where
  | complete
  | adderGet
  | notCallable
  | iteratorGet
  | openIterator
  | capture
  | advance
  | done
  | value
  | notPair
  | first
  | second
  | add
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Reason where
  | typeError
  | thrown (error : Value)
  deriving Repr, Lean.ToExpr, DecidableEq

def Reason.completion : Reason → Completion Value
  | .typeError => .typeError
  | .thrown e => .throwValue e

structure Record where
  adder : ObjectId
  iter : ObjectId
  next : Value
  deriving Repr, Lean.ToExpr

inductive Frame where
  | start (source : Option ObjectId)
  | check (source : ObjectId) (adder : Value)
  | acquire (source adder : ObjectId)
  | openIt (source adder : ObjectId) (method : Value)
  | capture (adder iterator : ObjectId)
  | advance (r : Record)
  | done (r : Record) (item : ObjectId)
  | value (r : Record) (item : ObjectId)
  | entry (r : Record) (item : Value)
  | first (r : Record) (item : ObjectId)
  | second (r : Record) (item : ObjectId) (k : Value)
  | add (r : Record) (args : List Value)
  | close (iterator : ObjectId) (phase : Origin) (prior : Reason)
  | stop (phase : Origin) (exit : Completion Value)
  deriving Repr, Lean.ToExpr

inductive Action where
  | jump (next : Frame)
  | read (i : ObjectId) (k : Key) (success : Value → Frame) (failure : Reason → Frame)
  | invoke (fn : Value) (i : ObjectId) (args : List Value)
      (success : Value → Frame) (failure : Reason → Frame)
  | close (it : ObjectId) (stage : Origin) (reason : Reason)
  | terminal

def fail (stage : Origin) (reason : Reason) : Frame := .stop stage reason.completion
def complete (ctx : Context) : Frame := .stop .complete (.normal (.object ctx.self))

def asObject (success : ObjectId → Frame) (fallback : Frame) : Value → Frame
  | .object i => success i
  | _ => fallback

variable {S : Type}

def action (ctx : Context) (ops : Hooks S) (h : Heap S) : Frame → Action
  | .start none => .jump (complete ctx)
  | .start (some i) => .read ctx.self ctx.adder (.check i) (fail .adderGet)
  | .check source adder => .jump <| asObject
      (fun a => if ops.callable h a then .acquire source a else .stop .notCallable .typeError)
      (.stop .notCallable .typeError) adder
  | .acquire i a => .read i (.symbol ctx.symbol) (.openIt i a) (fail .iteratorGet)
  | .openIt i a (.object fn) =>
    if ops.callable h fn then .invoke (.object fn) i []
      (asObject (.capture a) (.stop .openIterator .typeError)) (fail .openIterator)
    else .jump (.stop .iteratorGet .typeError)
  | .openIt .. => .jump (.stop .iteratorGet .typeError)
  | .capture a i => .read i nextKey (fun method => .advance ⟨a,i,method⟩) (fail .capture)
  | .advance r => .invoke r.next r.iter []
      (asObject (.done r) (.stop .advance .typeError)) (fail .advance)
  | .done r item => .read item doneKey
      (fun v => if Properties.truthy v then complete ctx else .value r item) (fail .done)
  | .value r item => .read item valueKey (.entry r) (fail .value)
  | .entry r v => .jump <| if ctx.kind.paired then
      asObject (.first r) (.close r.iter .notPair .typeError) v
    else .add r [v]
  | .first r i => .read i (indexKey 0) (.second r i) (.close r.iter .first)
  | .second r i k => .read i (indexKey 1) (fun v => .add r [k,v]) (.close r.iter .second)
  | .add r args => .invoke (.object r.adder) ctx.self args (fun _ => .advance r) (.close r.iter .add)
  | .close it stage prior => .close it stage prior
  | .stop .. => .terminal

def dispatch (ok : Value → Frame) (bad : Reason → Frame) : Completion Value → Frame
  | .normal v => ok v
  | .throwValue err => bad (.thrown err)
  | .typeError => bad .typeError

def call (ops : Hooks S) (h : Heap S) (self : ObjectId) (args : List Value) :
    Value → Outcome S Value
  | .object fn =>
    if ops.callable h fn then ops.call fn (.object self) args h else (.typeError,h)
  | _ => (.typeError,h)

def perform (ops : Hooks S) (h : Heap S) : Action → Option (Frame × Heap S)
  | .terminal => none
  | .jump q => some (q,h)
  | .read i k ok bad => do
    let (out,t) ← Objects.get ops.call h i k (.object i) h.nodes.length
    return (dispatch ok bad out,t)
  | .invoke fn self args ok bad =>
    let (out,t) := call ops h self args fn
    some (dispatch ok bad out,t)
  | .close i stage prior => do
    let (out,t) ← Assignment.Closing.close ops h i prior.completion
    return (.stop stage out,t)

def tick (ctx : Context) (ops : Hooks S) (h : Heap S) (p : Frame) :=
  perform ops h (action ctx ops h p)

structure End (S : Type) where
  phase : Origin
  result : Completion Value
  heap : Heap S

def stopped : Frame → Option (Origin × Completion Value)
  | .stop stage result => some (stage,result)
  | _ => none

def run (ctx : Context) (ops : Hooks S) : Nat → Heap S → Frame → Option (End S)
  | 0,_,_ => none
  | n+1,h,p =>
    match stopped p with
    | some (stage,result) => some ⟨stage,result,h⟩
    | none => do
      let (q,t) ← tick ctx ops h p
      run ctx ops n t q

end Constructor

end JsProof.Objects.Keyed
