import Test262TypedAnswer

/-!
Read a typed predicate and the surrounding ordinary array of captured values. A zero-argument unshift is a distinct operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerBool
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)

open TypedAnswer (Batch Trial Body Seed)
open ArrayCallback.Dense (buffer)

abbrev Tokens := Lex.Tokens
def lexAll := TypedAnswer.lexAll

inductive Case where
  | everyFail | someFail | someHit | unchanged
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  family : Family
  shape : Case
  rows : List V
  n : Nat
  count : Nat
  answer : Bool
  deriving Repr, Lean.ToExpr

namespace Read
open TypedAnswer.Read (ret endAll block ctor)
open TypedCallback.Read (increment nat)

def symbol : Parts := [.word "Symbol",.lp,.str (ascii "1"),.rp]
def external : Parts := binding "s" ++ symbol ++ [.semi]
def counter : Parts := binding "called" ++ [.decimal 0,.semi]
def each : Parts := [.dot,.word "forEach",.lp,.word "function",.lp,.word "val",.rp,.lc]
def invoke : Parts := binding "result" ++ [.word "sample"]
def argument (v : String) : Parts := [.word v,.dot,.word "length"]
def close : Parts := [.semi] ++ endAll
def countCheck : Parts := same ++ [.word "called",.comma]
def resultCheck : Parts := same ++ [.word "result",.comma]

def atom (k : Case) (i : Nat) : Reader V := fun t => do
  if k = .unchanged ∨ k = .someHit then
    if let some t := take (if k = .unchanged then symbol else [.word "s"]) t then
      return (.symbol (if k = .unchanged then TypedAnswer.base+i else TypedAnswer.base),t)
    if let some t := take [.lc,.rc] t <|> take [.lb,.rb] t then
      return (.object (TypedAnswer.base+i),t)
  let (x,t) ← datum t
  return (.primitive x,t)

def list (k : Case) : Nat → Nat → Reader (List V)
  | 0,_,_ => none
  | n+1,i,t => do
    let (x,t) ← atom k i t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list k n (i+1) (← take [.comma] t)
    return (x::xs,t)

def boolean : Reader Bool := fun t => do
  let (v,t) ← datum t
  let .flag b := v | none
  return (b,t)

def call : Reader Method := fun t => do
  let (op,t) ← method (← take invoke t)
  return (op,← increment "called" (← take block t))

def unshift (f : Family) (t : Tokens) : Option Program := do
  let (xs,t) ← list .unchanged 16 0 (← take (counter ++ binding "values" ++ [.lb]) t)
  let t ← take ([.semi] ++ binding "sample" ++ ctor ++ argument "values" ++ [.rp,.rp,.semi]) t
  let (.every,t) ← call t | none
  let t ← take ([.word "values",.dot,.word "unshift",.lp,.rp] ++ close) (← ret t)
  let t ← finish (← take (countCheck ++ argument "sample") t)
  let (b,t) ← boolean (← take resultCheck t)
  let [] ← take endAll (← finish t) | none
  return ⟨f,.unchanged,xs,xs.length,xs.length,b⟩

def condition (hit : Bool) (t : Tokens) : Option Tokens := do
  let ⟨.equal _ false,_,_⟩::t ← take [.word "if",.lp,.word "called"] t | none
  let t ← ret (← take [.decimal 1,.rp,.lc] t)
  take [.word (if hit then "false" else "true"),.semi,.rc] t

def message (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] t)
  take [.plus,.word "val",.rp,.semi] t

def guardedMessage (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take (binding "msg") t)
  let ⟨.equal true false,_,_⟩::t ← take [.plus,.lp,.word "val"] t | none
  let (_,t) ← text (← take [.word "s",.word "?"] t)
  take [.colon,.word "val",.rp,.semi] t

def nested (declared : Bool) (f : Family) (t : Tokens) : Option Program := do
  let (.count n,t) ← TypedAnswer.Read.sample "sample" t | none
  let (xs,t) ← list (if declared then .someHit else .everyFail) 16 0 (← take [.lb] t)
  let (op,t) ← call (← take (each ++ counter) t)
  let k ← match op with
    | .every => do guard (!declared); pure Case.everyFail
    | .someOf => pure (if declared then .someHit else .someFail)
    | _ => none
  let t ← if k = .someFail then some t else condition declared t
  let t ← take ([.word "val"] ++ close ++ countCheck) (← ret t)
  let (calls,t) ← nat t
  let t ← if k = .everyFail then message t else finish t
  let t ← if declared then guardedMessage t else some t
  let (b,t) ← boolean (← take resultCheck t)
  let t ← if declared then take [.comma,.word "msg",.rp,.semi] t else message t
  let [] ← take (endAll ++ endAll) t | none
  return ⟨f,k,xs,n,calls,b⟩

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := take Read.external ts then
    let (f,t) ← family t
    return ← Read.nested true f t
  let (f,t) ← family ts
  Read.unshift f t <|> Read.nested false f t

def Program.trial (p : Program) (x : V) : Trial :=
  let body := match p.shape with
    | .everyFail => Body.count 1 (flag true) x
    | .someHit => .count 1 (flag false) x
    | .someFail => .fixed x
    | .unchanged => .fixed (num p.rows.length)
  let op := match p.shape with
    | .everyFail | .unchanged => Method.every
    | .someHit | .someFail => .someOf
  ⟨op,body,flag p.answer,some p.count,none⟩

def Program.batch (p : Program) : Batch :=
  let xs := if p.shape = .unchanged then ([.undef] : List V) else p.rows
  ⟨.count p.n,xs.map p.trial⟩

def Program.core (p : Program) : TypedAnswer.Program := ⟨p.family,[p.batch]⟩

def verify (p : Program) :=
  decide (p.rows.length ≤ 16 ∧ (p.shape = .unchanged → p.n = p.rows.length ∧ p.count = p.n)) &&
    TypedAnswer.verify p.core
end JsProof.Test262.TypedAnswerBool
