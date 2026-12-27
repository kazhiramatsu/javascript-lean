import Test262PromiseMethod
import Test262AsyncPromiseIterLex

/-!
Two levels of eager array arguments suffice for nested Promise.all
and Promise.race clients. Every reaction capability is associated with
an immutable listener during the synchronous part. The host uses the
native PromiseMethod ledger. No callback can add another subscriber.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open Values (Datum)
open PromiseMethod (Head Pair World Job)
open Async (Outcome)

inductive Test where
  | sequence
  | length (n : Nat)
  | same (v : Datum)
  | aggregate
  | errors (size : Nat)
  | reason (index : Nat) (v : Datum)
  | compare (expected : List Datum)
  deriving Repr, Lean.ToExpr

inductive Command where
  | push (n : Nat)
  | assert (check : Test)
  | returnSequence
  | fail
  deriving Repr, Lean.ToExpr

inductive Handler where
  | absent
  | done
  | code (body : List Command)
  deriving Repr, Lean.ToExpr

structure Link where
  fulfilled : Handler
  rejected : Handler
  deriving Repr, Lean.ToExpr

def Link.choose (p : Link) (r : Outcome) : Handler :=
  if r.isRejection then p.rejected else p.fulfilled

inductive Leaf where
  | literal (v : Datum)
  | head (h : Head)
  deriving Repr, Lean.ToExpr

inductive Origin (α : Type) where
  | simple (value : Leaf)
  | collect (op : AsyncPromiseIter.Op) (items : List α)
  deriving Repr, Lean.ToExpr

structure Term (α : Type) where
  start : Origin α
  links : List Link
  deriving Repr, Lean.ToExpr

abbrev Argument := Term Leaf
abbrev Expression := Term Argument

inductive Statement where
  | init (first : Option Nat)
  | push (n : Nat)
  | eval (name : Option String) (expr : Expression)
  deriving Repr, Lean.ToExpr

structure File where
  statements : List Statement
  compare : Bool
  deriving Repr, Lean.ToExpr

structure Group where
  cap : Pair
  payload : Nat
  op : AsyncPromiseIter.Op
  count : Nat
  deriving Repr

def Group.value (g : Group) := Async.Value.object g.payload

inductive Route where
  | client (link : Link)
  | element (g : Group) (index : Nat)
  deriving Repr

structure Listener where
  serial : Nat
  source : Nat
  cap : Pair
  route : Route
  deriving Repr

def Listener.tag (l : Listener) : PromiseMethod.Tag :=
  .reaction l.cap (.thenPair .absent .absent)

structure Entry where
  listener : Listener
  arg : Outcome
  before : List Async.Value
  after : List Async.Value
  deriving Repr

def Entry.job (e : Entry) : Job := (e.listener.tag,e.arg)

structure State where
  world : World := { helpers := true }
  listeners : List Listener := []
  groups : List Group := []
  entries : List Entry := []
  deriving Repr

def State.replace (s : State) (w : World) := {s with world := w}

abbrev Eval (α : Type) := State → α → Option (Async.Value × State)

abbrev Rows := List (Nat × Outcome)

def row (g : Group) (l : Listener) (r : Outcome) : Option (Nat × Outcome) :=
  match l.route with
  | .element owner i => if g.cap = owner.cap then some (i,r) else none
  | _ => none

def State.rows (s : State) (g : Group) : Rows :=
  s.entries.filterMap fun e => row g e.listener e.arg

end JsProof.Test262.AsyncPromiseOrder
