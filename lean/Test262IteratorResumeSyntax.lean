import ObjectIteratorLazyLaws
import ObjectIteratorGate
import Test262IteratorPlanRealm
import ObjectArrayCreate

/-!
Re-entrant synchronous requests on a single new Iterator Helper.
The object, class and generator entry forms use disjoint identifiers.
Top-level and nested result observations retain their actual requests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorPlan.lexAll

inductive Expect where
  | value (v : Datum) (done : Bool)
  | typeError
  deriving Repr, Lean.ToExpr

structure Check where
  request : Request
  expect : Expect
  deriving Repr, Lean.ToExpr

inductive Counter where
  | calls
  | entries
  | loops
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Observation where
  | check (query : Check)
  | same (slot : Counter) (value : Number)
  deriving Repr, Lean.ToExpr

inductive Body where
  | emit (value : Datum)
  | fail
  | reenter
  | loop
  deriving Repr, Lean.ToExpr

structure Underlying where
  next : Body
  /-- An absent method, a plain counter update, or an update with a nested check. -/
  close : Option (Option Check) := none
  deriving Repr, Lean.ToExpr

inductive Function where
  | fail
  | literal (v : Datum)
  | identity
  | wrap
  | inner
  | reenter
  deriving Repr, Lean.ToExpr

inductive Argument where
  | limit (d : Datum)
  | callback (code : Function)
  deriving Repr, Lean.ToExpr

inductive Style where
  | direct
  | derived
  | generator
  deriving Repr, Lean.ToExpr, DecidableEq

structure Setup where
  style : Style
  outer : Underlying
  inner : Option Underlying
  method : Method
  argument : Argument
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  operations : List Observation
  deriving Repr, Lean.ToExpr

namespace Read

def request (subject : String) : Reader Request := fun t => do
  let (verb,t) ← word (← take [.word subject,.dot] t)
  let q ← match verb with
    | "next" => some Request.next
    | "return" => some Request.leave
    | _ => none
  return (q,← take [.lp,.rp,.semi] t)

def sameStart := take [.word "assert",.dot,.word "sameValue",.lp]

def field (name : String) (t : Tokens) :=
  do take [.word "result",.dot,.word name,.comma] (← sameStart t)

def check (subject : String) : Reader Check := fun t => do
  if let some t := take [.word "var",.word "result",.eq] t then
    let (q,t) ← request subject t
    let (v,t) ← datum (← field "value" t)
    let t ← take [.rp,.semi] t
    let (b,t) ← IteratorPlan.Read.readBool (← field "done" t)
    return (⟨q,.value v b⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  let (q,t) ← request subject t
  return (⟨q,.typeError⟩,← take [.rc,.rp,.semi] t)

def count : Reader Counter := fun t => do
  let (x,t) ← word t
  match x with
  | "returnCallCount" => return (.calls,t)
  | "enterCount" => return (.entries,t)
  | "loopCount" => return (.loops,t)
  | _ => none

def observation (subject : String) : Reader Observation := fun t => do
  if let some t := sameStart t then
    let (x,t) ← count t
    let (v,t) ← KeyedTable.Read.number (← take [.comma] t)
    return (.same x v,← take [.rp,.semi] t)
  let (q,t) ← check subject t
  return (.check q,t)

def observations (subject : String) : Nat → Tokens → Option (List Observation)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (o,t) ← observation subject t
    return o :: (← observations subject n t)

end Read
end JsProof.Test262.IteratorResume
