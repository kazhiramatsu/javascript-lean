import Test262TypedStaticValues
import ObjectIteratorAppend
import ObjectCallbackFrames

/-!
Calls to the inherited %TypedArray%.from mapper. The argument list is
independent of the number of formal parameters. A fresh assignment to
the variable named global denotes Script this at the point of declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open TypedCtorProto.Read (ending)
open TypedArrays.Static (Context Ops Runs run End Compatible)
open TypedArrays.Species (number)
open TypedStaticValues (State Memory Source Batch mapId Supported allocated Views)
open TypedStaticGate (ordinary)
open TypedArrayStates (targetId target)
open Assign (lengthKey indexKey)
open Iteration.Indexed (read)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Receiver where
  | global | explicit | missing
  deriving Repr, Lean.ToExpr

inductive Report where
  | parameters (value : Datum) (index count : Nat)
  | receiver (which : Receiver)
  deriving Repr, Lean.ToExpr

inductive Body where
  | pair | empty | first
  deriving Repr, Lean.ToExpr

inductive Answer where
  | implicit | bigZero | identity
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  slots : List (Option V)
  object : Bool
  body : Body
  answer : Answer
  expected : List Report
  deriving Repr, Lean.ToExpr

def Program.input (p : Program) := Source.array p.slots

/-- Only the input, constructor and group fields are used. The values
profile's mapper, verification and contract are replaced by this profile. -/
def Program.base (p : Program) : Batch :=
  ⟨.direct p.family,p.input,false,.absent,.values [] false none⟩

namespace Read

def rows : Nat → Nat → Reader (List Report)
  | 0,_,t => some ([],t)
  | n+1,k,t => do
    let start := same ++ [.word "results",.lb,.decimal k,.rb]
    let (v,t) ← datum (← take (start ++ [.dot,.word "kValue",.comma]) t)
    let (i,t) ← nat (← take (start ++ [.dot,.word "k",.comma]) (← finish t))
    let (cnt,t) ← nat (← take (start ++ [.dot,.word "argsLength",.comma]) (← finish t))
    let (xs,t) ← rows n (k+1) (← finish t)
    return (.parameters v i cnt :: xs,t)

def selves (obj glob : Bool) : Nat → Nat → Reader (List Report)
  | 0,_,t => some ([],t)
  | n+1,k,t => do
    let (name,t) ← word (← take (same ++ [.word "results",.lb,.decimal k,.rb,.comma]) t)
    let r ← match name with
      | "thisArg" => if obj then some Receiver.explicit else none
      | "global" => if glob then some .global else none
      | "undefined" => some .missing
      | _ => none
    let (xs,t) ← selves obj glob n (k+1) (← finish t)
    return (.receiver r :: xs,t)

def push : Parts := [.word "results",.dot,.word "push",.lp]

def callback : Reader Body := fun t => do
  let t ← take (binding "mapfn" ++ [.word "function",.lp]) t
  if let some t := take [.word "kValue",.comma,.word "k",.rp,.lc] t then
    let t ← take (push ++ [.lc,.word "kValue",.colon,.word "kValue",.comma,
      .word "k",.colon,.word "k",.comma,.word "argsLength",.colon,.word "arguments",
      .dot,.word "length",.rc,.rp,.semi]) t
    return (.pair,t)
  let param := take [.word "x"] t
  let t ← take ([.rp,.lc] ++ push ++ [.word "this",.rp,.semi]) (param.getD t)
  return (if param.isSome then .first else .empty,t)

def answer (body : Body) : Reader Answer := fun t => do
  if let some t := take [.rc,.semi] t then return (.implicit,t)
  let t ← take [.word "return"] t
  let ⟨_,_,false⟩::_ := t | none
  match body with
  | .first => return (.identity,← take [.word "x",.semi,.rc,.semi] t)
  | _ =>
    let (.big 0,t) ← datum t | none
    return (.bigZero,← take [.semi,.rc,.semi] t)

def localArray : Reader (List (Option V)) := fun t => do
  let (.array xs,t) ← TypedStaticValues.Read.array false t | none
  return (xs,t)

def decl : Reader (Option (List (Option V))) := fun t => do
  let some t := take (binding "source") t | return (none,t)
  let (xs,t) ← localArray t
  return (some xs,← take [.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (src,t) ← Read.decl t
  let explicit := take (binding "thisArg" ++ [.lc,.rc,.semi]) t
  let glob := take (binding "global" ++ [.word "this",.semi]) (explicit.getD t)
  let ((family,false),t) ← TypedStaticValues.Read.family (glob.getD (explicit.getD t)) | none
  let t ← take (binding "results" ++ [.lb,.rb,.semi]) t
  let (body,t) ← Read.callback t
  let (answer,t) ← Read.answer body t
  let t ← take [.word "TA",.dot,.word "from",.lp] t
  let (xs,t) ← match src with
    | none => Read.localArray t
    | some xs => (take [.word "source"] t).map fun rest => (xs,rest)
  let t ← take [.comma,.word "mapfn"] t
  let t ← take (if explicit.isSome then [.comma,.word "thisArg"] else []) t
  let (n,t) ← nat (← take ([.rp,.semi] ++ same ++ [.word "results",.dot,.word "length",.comma]) t)
  guard (0 < n ∧ n ≤ 6)
  let t ← finish t
  let (claims,t) ← match body with
    | .pair => Read.rows n 0 t
    | _ => Read.selves explicit.isSome glob.isSome n 0 t
  let [] ← take ending t | none
  return ⟨family,xs,explicit.isSome,body,answer,claims⟩
end JsProof.Test262.TypedStaticMap
