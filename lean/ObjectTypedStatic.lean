import ObjectIteratorMoves
import ObjectTypedSpecies
import ObjectArraySearchWindow

/-!
ECMA-262 2025 23.2.2.1–2 and 23.2.4.2. A typed static method
materializes an iterable before invoking the constructor. Reads on
the array-like branch remain interleaved with mapping and Set.
The machine never creates an untyped fallback array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Static
open Values

open Iteration (Record Move)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
open Species (number)
variable {S : Type}

inductive Input where
  | ofItems (xs : List Value)
  | from (src mapper thisArg : Value) (iterator : SymbolId)

structure Context where
  ctor : Value
  args : Input

structure Ops (S : Type) where
  hooks : Hooks S
  constructor : Heap S → ObjectId → Bool
  construct : Heap S → ObjectId → List Value → Option (Outcome S Value)
  slots : Heap S → Slots
  load : Heap S → Observe
  length : Heap S → ObjectId → Option (Outcome S Nat)
  put : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)

inductive Phase where
  | ctor | mapper | lookup | length | openIt | next | pull (whereAt : Spread.Access)
  | construct | validate | read | apply | put | result
  deriving DecidableEq, Repr

inductive Route where
  | like (i : ObjectId) (n : Nat)
  | dense (xs : List Value)

def Route.size : Route → Nat
  | .like _ n => n
  | .dense xs => xs.length

inductive Frame where
  | start
  | source (i : ObjectId) (symbol : SymbolId)
  | method (i : ObjectId) (fn : Value)
  | capture (iter : ObjectId)
  | collect (iter : Record) (acc : List Value)
  | build (route : Route)
  | validate (route : Route) (candidate : Value)
  | poll (id : ObjectId) (k : Nat) (rest : Route)
  | map (id : ObjectId) (k : Nat) (rest : Route) (x : Value)
  | write (id : ObjectId) (k : Nat) (rest : Route) (x : Value)
  | stop (atOp : Phase) (status : Completion Value)

inductive Operation : Type → Type where
  | get (self : ObjectId) (key : Key) : Operation Value
  | call (fn self : Value) (args : List Value) : Operation Value
  | capture (iter : ObjectId) : Operation Record
  | length (i : ObjectId) : Operation Nat
  | construct (id : ObjectId) (args : List Value) : Operation Value
  | put (id : ObjectId) (k : Nat) (x : Value) : Operation Unit

inductive Action where
  | jump (q : Frame)
  | perform {α : Type} (op : Operation α) (site : Phase) (ok : α → Frame)
  | step (r : Record) (k : Move → Frame)
  | blocked

def callable (ops : Ops S) (h : Heap S) : Value → Bool
  | .object fn => ops.hooks.callable h fn
  | _ => false

def constructor (ops : Ops S) (h : Heap S) : Value → Bool
  | .object fn => ops.constructor h fn
  | _ => false

def begin (args : Input) (ops : Ops S) (h : Heap S) : Action :=
  match args with
  | .ofItems xs => .jump (.build (.dense xs))
  | .from src mapper _ sym =>
    if mapper ≠ .undef ∧ callable ops h mapper = false then .jump (.stop .mapper .typeError)
    else match src with
    | .object i => .jump (.source i sym)
    | .primitive .null | .primitive .undef => .jump (.stop .lookup .typeError)
    | _ => .blocked

def opened : Value → Frame
  | .object i => .capture i
  | _ => .stop .openIt .typeError

def collect (r : Record) (acc : List Value) : Move → Frame
  | .failed stage why => .stop (.pull stage) why.completion
  | .item x => .collect r (x::acc)
  | .exhausted => .build (.dense acc.reverse)

def inspected (n : Nat) : Completion Witness → Completion Witness
  | .normal w => Species.check w.view.element (.size n) w
  | .throwValue e => .throwValue e
  | .typeError => .typeError

def validateResult (ops : Ops S) (h : Heap S) (n : Nat) (candidate : Value) :=
  inspected n (validate (ops.slots h) (ops.load h) candidate)

def select (ops : Ops S) (h : Heap S) (route : Route) (candidate : Value) : Frame :=
  match validateResult ops h route.size candidate with
  | .normal w => .poll w.id 0 route
  | .typeError => .stop .validate .typeError
  | .throwValue e => .stop .validate (.throwValue e)

def action (ctx : Context) (ops : Ops S) (h : Heap S) : Frame → Action
  | .start =>
    if constructor ops h ctx.ctor then begin ctx.args ops h
    else .jump (.stop .ctor .typeError)
  | .source i sym => .perform (.get i (.symbol sym)) .lookup (.method i)
  | .method i fn => match fn with
    | .primitive .null | .primitive .undef => .perform (.length i) .length fun n => .build (.like i n)
    | _ => if callable ops h fn then .perform (.call fn (.object i) []) .openIt opened
      else .jump (.stop .lookup .typeError)
  | .capture iter => .perform (.capture iter) .next (fun r => .collect r [])
  | .collect r acc => .step r (collect r acc)
  | .build route =>
    if route.size ≤ ArraySearch.limit then
      match ctx.ctor with
      | .object fn => .perform (.construct fn [number route.size]) .construct (.validate route)
      | _ => .blocked
    else .blocked
  | .validate route obj => .jump (select ops h route obj)
  | .poll id k route => match route with
    | .dense [] | .like _ 0 => .jump (.stop .result (.normal (.object id)))
    | .dense (x::xs) => .jump (.map id k (.dense xs) x)
    | .like i (n+1) => .perform (.get i (Assign.indexKey k)) .read (.map id k (.like i n))
  | .map id k rest x => match ctx.args with
    | .ofItems _ | .from _ (.primitive .undef) _ _ => .jump (.write id k rest x)
    | .from _ fn thisArg _ =>
      .perform (.call fn thisArg [x,number k]) .apply (.write id k rest)
  | .write id k rest x =>
    .perform (.put id k x) .put (fun _ => .poll id (k+1) rest)
  | .stop .. => .blocked

end JsProof.Objects.TypedArrays.Static
