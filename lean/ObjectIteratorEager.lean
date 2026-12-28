import ObjectIteratorDemand

/-!
Eager iterator operations in ECMA-262 2025 §§27.1.4.3, 5, 7, 9, 10
and 12, starting at a validated callback and captured iterator record.
The array branch exposes the ordered argument of CreateArrayFromList.
The caller is responsible for actually allocating that result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Eager
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Op where
  | every (fn : ObjectId)
  | someTrue (fn : ObjectId)
  | find (fn : ObjectId)
  | forEach (fn : ObjectId)
  | reduce (fn : ObjectId) (acc : Option Value)
  | collect (rev : List Value)

structure Cursor where
  op : Op
  index : Nat := 0

inductive Result where
  | value (v : Value)
  | items (xs : List Value)

abbrev Exit := Completion Result

inductive Event where
  | more (next : Cursor)
  | stop (exit : Exit)

abbrev Transfer (S : Type) := Event × Heap S

def truth (b : Bool) : Exit := .normal (.value (.primitive (.flag b)))

def exhausted : Op → Exit
  | .every _ => truth true
  | .someTrue _ => truth false
  | .find _ | .forEach _ => .normal (.value .undef)
  | .reduce _ none => .typeError
  | .reduce _ (some a) => .normal (.value a)
  | .collect rev => .normal (.items rev.reverse)

def failure : Reason → Exit
  | .typeError => .typeError
  | .thrown e => .throwValue e

def unwind (ops : Hooks S) (r : Record) (h : Heap S) (prior : Exit) :
    Option (Transfer S) := do
  let (exit,t) ← close ops h r.iterator prior
  return (.stop exit,t)

def proceed (h : Heap S) (op : Op) (i : Nat) : Option (Transfer S) :=
  some (.more ⟨op,i+1⟩,h)

def answer (ops : Hooks S) (r : Record) (c : Cursor) (v : Value) (h : Heap S) (w : Value) :
    Option (Transfer S) :=
  match c.op with
  | .every _ =>
    if Properties.truthy w then proceed h c.op c.index else unwind ops r h (truth false)
  | .someTrue _ =>
    if Properties.truthy w then unwind ops r h (truth true) else proceed h c.op c.index
  | .find _ =>
    if Properties.truthy w then unwind ops r h (.normal (.value v)) else proceed h c.op c.index
  | .forEach _ => proceed h c.op c.index
  | .reduce fn (some _) => proceed h (.reduce fn (some w)) c.index
  | _ => none

def callback (ops : Hooks S) (r : Record) (c : Cursor) (v : Value) (h : Heap S)
    (fn : ObjectId) (args : List Value) : Option (Transfer S) :=
  match ops.call fn .undef args h with
  | (.throwValue e,t) => unwind ops r t (.throwValue e)
  | (.typeError,t) => unwind ops r t .typeError
  | (.normal w,t) => answer ops r c v t w

def index (n : Nat) : Value := .primitive (.number (.ofNat n))

def accept (ops : Hooks S) (r : Record) (c : Cursor) (h : Heap S) (v : Value) :
    Option (Transfer S) :=
  match c.op with
  | .every fn | .someTrue fn | .find fn | .forEach fn =>
    callback ops r c v h fn [v,index c.index]
  | .reduce fn none => proceed h (.reduce fn (some v)) c.index
  | .reduce fn (some a) => callback ops r c v h fn [a,v,index c.index]
  | .collect rev => proceed h (.collect (v :: rev)) c.index

def after (ops : Hooks S) (r : Record) (c : Cursor) : Move × Heap S → Option (Transfer S)
  | (.failed _ why,h) => some (.stop (failure why),h)
  | (.exhausted,h) => some (.stop (exhausted c.op),h)
  | (.item v,h) => accept ops r c h v

def tick (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) : Option (Transfer S) :=
  (step ops true r h).bind (after ops r c)

def drive (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) :
    Nat → Option (Outcome S Result)
  | 0 => none
  | n+1 => do
    let (event,t) ← tick ops r h c
    match event with
    | .more next => drive ops r t next n
    | .stop exit => return (exit,t)

end Eager

end JsProof.Objects.Iteration
