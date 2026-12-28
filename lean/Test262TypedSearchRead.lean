import Test262TypedSearchKey
import Test262TypedCallbackLengthDescriptor
import Test262TypedCtorBufferRead

/-!
The helper and constructor argument factory are lexical bindings.
The reader checks receiver ownership, the offset binding and every
asserted completion. A detached callback has exactly one invocation,
with a fresh buffer per visit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive From where
  | absent
  | literal (d : Datum)
  | returning (n : Nat)
  | symbol
  | poison
  | detach
  deriving Repr, Lean.ToExpr

inductive Needle where
  | absent
  | literal (d : Datum)
  | array (d : Datum)
  | poison
  deriving Repr, Lean.ToExpr

inductive Expected where
  | returns (x : Datum)
  | caught (test : Bool)
  deriving Repr, Lean.ToExpr

structure Call where
  method : Method
  needle : Needle
  start : From
  expected : Expected
  deriving Repr, Lean.ToExpr

inductive Data where
  | empty | count (n : Nat) | list (items : Column)
  deriving Repr, Lean.ToExpr

structure Site where
  data : Data
  calls : List Call
  deriving Repr, Lean.ToExpr

inductive Mode where
  | direct | all | detach
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  mode : Mode
  family : Family
  hide : Bool
  sites : List Site
  deriving Repr, Lean.ToExpr

namespace Read

def method : Reader Method := fun t => do
  let (s,t) ← word t
  match s with
  | "includes" => return (.includes,t)
  | "indexOf" => return (.indexOf,t)
  | "lastIndexOf" => return (.lastIndexOf,t)
  | _ => none

def needle : Reader Needle := fun t => do
  if let some t := take [.lc,.word "valueOf",.colon,.word "Test262Error",.dot,
      .word "thrower",.rc] t then return (.poison,t)
  if let some t := take [.lb] t then
    let (x,t) ← datum t
    return (.array x,← take [.rb] t)
  let (x,t) ← datum t
  return (.literal x,t)

def fromIndex (env : From) : Reader From := fun t => do
  if let some (x,t) := datum t then
    if let .text s := x then
      guard (s.length ≤ 15 && s.all (fun c => 48 ≤ c && c ≤ 57))
    return (.literal x,t)
  let name ← match env with
    | .poison | .symbol | .detach => some "fromIndex"
    | .returning _ => some "obj"
    | _ => none
  return (env,← take [.word name] t)

def arguments (env : From) : Reader (Needle × From) := fun t => do
  if let some t := take [.rp] t then return ((.absent,.absent),t)
  let (n,t) ← needle t
  if let some t := take [.rp] t then return ((n,.absent),t)
  let (a,t) ← fromIndex env (← take [.comma] t)
  return ((n,a),← take [.rp] t)

def invocation (x : String) (env : From) : Reader (Method × Needle × From) := fun t => do
  let (m,t) ← method (← take [.word x,.dot] t)
  let (args,t) ← arguments env (← take [.lp] t)
  return ((m,args),t)

def check (x : String) (env : From) : Reader Call := fun t => do
  if let some t := take same t then
    let ((m,n,a),t) ← invocation x env t
    let (d,t) ← datum (← take [.comma] t)
    return (⟨m,n,a,.returns d⟩,← finish t)
  let ((ex,arrow),t) ← TypedCtorBuffer.Read.begin t
  let test ← match ex with
    | .typeError => some false
    | .testError => some true
    | _ => none
  let ((m,n,a),t) ← invocation x env t
  let t ← take (if arrow then [] else [.semi,.rc]) t
  return (⟨m,n,a,.caught test⟩,← finish t)

def checks (env : From) : Nat → Reader (List Call)
  | 0,_ => none
  | k+1,t => do
    let some (call,t') := check "sample" env t | return ([],t)
    let (rest,t) ← checks env k t'
    return (call::rest,t)

def create (f : Family) : Reader Data := fun t => do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t
  if let some t := take [.lb] t then
    let (xs,t) ← array f 9 t
    return (.list xs,← take [.rp,.rp,.semi] t)
  let (n,t) ← nat t
  return (.count n,← take [.rp,.rp,.semi] t)

def shadow (base : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp] ++ base ++
    [.comma,.str (ascii "length"),.comma,.lc,.word "value",.colon,.decimal 0,.rc,.rp,.semi]

def prototype (x : String) : Parts := [.word x,.dot,.word "prototype"]

def prefixSetup : Reader (From × Bool) := fun t => do
  if let some t := take (shadow (prototype "TypedArray")) t then return ((.absent,true),t)
  if let some t := take (binding "fromIndex") t then
    if let some t := take [.word "Symbol",.lp,.str (ascii "1"),.rp,.semi] t then
      return ((.symbol,false),t)
    let t ← take ([.lc,.word "valueOf",.colon] ++ simple ++ TypedCtorBuffer.Read.thrower ++
      [.rc,.rc,.semi]) t
    return ((.poison,false),t)
  if let some t := take (binding "obj" ++ [.lc,.word "valueOf",.colon] ++ simple ++
      [.word "return"]) t then
    let (n,t) ← nat t
    return ((.returning n,false),← take [.semi,.rc,.rc,.semi] t)
  return ((.absent,false),t)

def detachTokens : Parts :=
  [.word "const",.word "fromIndex",.eq,.lc,.word "valueOf",.lp,.rp,.lc,.word "$DETACHBUFFER",
    .lp,.word "sample",.dot,.word "buffer",.rp,.semi,.word "return",.decimal 0,.semi,.rc,.rc,.semi]

def exclude : Parts :=
  [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,.str (ascii "immutable"),.rb,.rp,.semi]

def detached (f : Family) : Reader Program := fun t => do
  let (data,t) ← create f (← take [.word "const",.word "sample",.eq] t)
  let (c,t) ← check "sample" .detach (← take detachTokens t)
  let .detach := c.start | none
  return (⟨.detach,f,false,[⟨data,[c]⟩]⟩,← take exclude t)

def multiple (f : Family) : Reader Program := fun t => do
  let t ← take (binding "ta1" ++ [.word "new",.word "TA",.lp,.rp,.semi]) t
  let (a,t) ← check "ta1" .absent t
  let (data,t) ← create f (← take (binding "ta2") t)
  let (b,t) ← check "ta2" .absent t
  return (⟨.all,f,false,[⟨.empty,[a]⟩,⟨data,[b]⟩]⟩,← take [.rc,.rp,.semi] t)

def main : Reader Program := fun t => do
  let ((env,hide),t) ← prefixSetup t
  let (f,t) ← TypedCallback.Read.family t
  if !hide then
    if let .absent := env then
      if let some p := detached f t then return p
      if let some p := multiple f t then return p
  let assigned : Parts := [.word "var",.word "sample",.semi,.word "sample",.eq]
  let (data,t) ← create f (← (take (binding "sample") t <|> take assigned t))
  let edits := shadow (prototype "TA") ++ shadow [.word "sample"]
  let t ← take (if hide then edits else []) t
  let (xs,t) ← checks env 33 t
  guard (!xs.isEmpty)
  let mode := if hide then Mode.direct else .all
  return (⟨mode,f,hide,[⟨data,xs⟩]⟩,← take (if hide then ending else [.rc,.rp,.semi]) t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.main t | none
  return p
end JsProof.Test262.TypedSearch
