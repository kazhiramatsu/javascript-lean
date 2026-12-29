import ObjectIteratorMoves
import ObjectArrayJoinPlan

/-!
Stage 3 Iterator Join, October 10 2026, §1.
GetIteratorDirect follows separator coercion, even for an empty
iterator. A coercion exception closes the receiver. A protocol
exception never closes it. Unknown model operations, insufficient
fuel or a string beyond the language limit give no outcome.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Join
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

structure Ops (S : Type) where
  hooks : Hooks S
  text : Heap S → Value → Option (Outcome S Text)

def delimiter (o : Ops S) (h : Heap S) : Value → Option (Outcome S Text)
  | .primitive .undef => some (.normal [44],h)
  | v => o.text h v

def element (o : Ops S) (h : Heap S) : Value → Option (Outcome S Text)
  | .primitive .undef | .primitive .null => some (.normal [],h)
  | v => o.text h v

structure Ready where
  record : Record
  sep : Text

def prepare (o : Ops S) (h : Heap S) (self separator : Value) :
    Option (Outcome S Ready) := do
  let .object it := self | return (.typeError,h)
  match ← delimiter o h separator with
  | (.typeError,t) => close o.hooks t it .typeError
  | (.throwValue e,t) => close o.hooks t it (.throwValue e)
  | (.normal sep,t) => return Outcome.map (fun r => ⟨r,sep⟩) (← direct o.hooks t it)

def lead (sep : Text) (first : Bool) (acc : Text) :=
  if first then some acc else ArrayJoin.append acc sep

inductive Turn where
  | another (acc : Text)
  | stop (answer : Completion Text)

abbrev Transition (S : Type) := Turn × Heap S

def failure : Reason → Completion Text
  | .typeError => .typeError
  | .thrown e => .throwValue e

def stop (out : Outcome S Text) : Transition S := (.stop out.1,out.2)

def append (o : Ops S) (r : Ready) (h : Heap S) (first : Bool) (acc : Text)
    (v : Value) : Option (Transition S) := do
  let front ← lead r.sep first acc
  match ← element o h v with
  | (.normal units,t) => return (.another (← ArrayJoin.append front units),t)
  | (.throwValue e,t) => return stop (← close o.hooks t r.record.iterator (.throwValue e))
  | (.typeError,t) => return stop (← close o.hooks t r.record.iterator .typeError)

def tick (o : Ops S) (r : Ready) (h : Heap S) (first : Bool) (acc : Text) :
    Option (Transition S) := do
  match ← step o.hooks true r.record h with
  | (.failed _ e,t) => return (.stop (failure e),t)
  | (.exhausted,t) => return (.stop (.normal acc),t)
  | (.item v,t) => append o r t first acc v

def scan (o : Ops S) (r : Ready) : Nat → Heap S → Bool → Text → Option (Outcome S Text)
  | 0,_,_,_ => none
  | n+1,h,first,acc => do
    match ← tick o r h first acc with
    | (.stop c,t) => return (c,t)
    | (.another acc,t) => scan o r n t false acc

def run (o : Ops S) (h : Heap S) (self separator : Value) (budget : Nat) :
    Option (Outcome S Text) := do
  match ← prepare o h self separator with
  | (.normal r,t) => scan o r budget t true []
  | (.throwValue e,t) => return (.throwValue e,t)
  | (.typeError,t) => return (.typeError,t)

end JsProof.Objects.Iteration.Join
