import ObjectIteratorControlLaws
import ObjectIteratorLimit

/-!
Iterator helper closures (§§27.1.4.2, 4, 6, 8 and 11). One transition
either requests another value, suspends with a continuation or exits.
A callback receives undefined as this and the value and numeric index.
The continuation stores counters at the next place they can be used.
No new outer step is taken while a flatMap inner record remains live.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Helper
open Assignment.Closing (Hooks Closed close close_iff)
open Guard (Limit)
open Keyed.Constructor (Reason)
variable {S : Type}

inductive Op where
  | drop (remaining : Limit)
  | take (remaining : Limit)
  | map (fn : ObjectId)
  | filter (fn : ObjectId)
  | flatMap (fn : ObjectId)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Cursor where
  op : Op
  index : Nat := 0
  deriving Repr, Lean.ToExpr, DecidableEq

def Cursor.advance (c : Cursor) : Cursor := {c with index := c.index + 1}

structure Closure (S : Type) where
  hooks : Hooks S
  outer : Record
  iterator : SymbolId

structure Point where
  cursor : Cursor
  inner : Option Record := none

inductive Action where
  | initialClose
  | stepOuter (getValue : Bool)
  | stepInner (r : Record)

def action (p : Point) : Action :=
  match p.inner with
  | some r => .stepInner r
  | none => match p.cursor.op with
    | .take (.finite 0) => .initialClose
    | .drop (.finite 0) => .stepOuter true
    | .drop _ => .stepOuter false
    | _ => .stepOuter true

abbrev Exit := Completion (Option Yielded)
inductive Event where
  | more (next : Point)
  | endAt (next : Cursor) (exit : Exit)

abbrev Transfer (S : Type) := Event × Heap S

def give (h : Heap S) (c : Cursor) (v : Value) (inner : Option Record := none) : Transfer S :=
  (.endAt c (.normal (some ⟨v,inner⟩)),h)

def again (h : Heap S) (c : Cursor) (inner : Option Record := none) : Transfer S :=
  (.more ⟨c,inner⟩,h)

def failure : Reason → Exit
  | .typeError => .typeError
  | .thrown e => .throwValue e

def unwind (f : Closure S) (h : Heap S) (c : Cursor) (pending : Exit) :
    Option (Transfer S) := do
  let (exit,t) ← close f.hooks h f.outer.iterator pending
  return (.endAt c exit,t)

def innerResult (f : Closure S) (c : Cursor) (r : Record) :
    Move × Heap S → Option (Transfer S)
  | (.failed _ why,h) => unwind f h c (failure why)
  | (.exhausted,h) => some (again h c.advance)
  | (.item v,h) => some (give h c v (some r))

def callUser (f : Closure S) (h : Heap S) (fn : ObjectId) (v : Value) (index : Nat) :
    Outcome S Value := f.hooks.call fn .undef [v,.primitive (.number (.ofNat index))] h

def flatten (f : Closure S) (h : Heap S) (c : Cursor) (mapped : Value) : Option (Transfer S) := do
  let (exit,t) ← flattenable f.hooks h f.iterator mapped
  match exit with
  | .typeError => unwind f t c .typeError
  | .throwValue e => unwind f t c (.throwValue e)
  | .normal r => return again t c (some r)

def callback (f : Closure S) (h : Heap S) (c : Cursor) (fn : ObjectId) (v : Value) :
    Option (Transfer S) := do
  let (exit,t) := callUser f h fn v c.index
  match exit with
  | .typeError => unwind f t c .typeError
  | .throwValue e => unwind f t c (.throwValue e)
  | .normal w =>
    match c.op with
    | .map _ => return give t c.advance w
    | .filter _ =>
      if Properties.truthy w then return give t c.advance v
      else return again t c.advance
    | .flatMap _ => flatten f t c w
    | _ => none

def accept (f : Closure S) (h : Heap S) (c : Cursor) (v : Value) : Option (Transfer S) :=
  match c.op with
  | .drop (.finite 0) => some (give h c v)
  | .drop (.finite (k+1)) => some (again h {c with op := .drop (.finite k)})
  | .drop .unbounded => some (again h c)
  | .take (.finite 0) => none
  | .take (.finite (k+1)) => some (give h {c with op := .take (.finite k)} v)
  | .take .unbounded => some (give h c v)
  | .map fn | .filter fn | .flatMap fn => callback f h c fn v

def outerResult (f : Closure S) (c : Cursor) : Move × Heap S → Option (Transfer S)
  | (.failed _ why,h) => some (.endAt c (failure why),h)
  | (.exhausted,h) => some (.endAt c (.normal none),h)
  | (.item v,h) => accept f h c v

def tick (f : Closure S) (h : Heap S) (p : Point) : Option (Transfer S) :=
  match action p with
  | .initialClose => unwind f h p.cursor (.normal none)
  | .stepOuter want => (step f.hooks want f.outer h).bind (outerResult f p.cursor)
  | .stepInner r => (step f.hooks true r h).bind (innerResult f p.cursor r)

/-- Exhausting this per-demand budget defers the source, without
returning a successful check or a catchable JavaScript error. -/
def drive (f : Closure S) (h : Heap S) (p : Point) : Nat → Option (Cursor × Outcome S (Option Yielded))
  | 0 => none
  | n+1 => do
    let (event,t) ← tick f h p
    match event with
    | .more next => drive f t next n
    | .endAt c exit => return (c,exit,t)

end Helper

end JsProof.Objects.Iteration
