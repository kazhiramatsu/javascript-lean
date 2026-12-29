import Test262TypedCallbackSyntax

/-!
The only regular expression literal is complete and primary. A
following comma, bracket or parenthesis is checked by the grammar.
Reject line breaks before arrows and postfix operators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target callbackId firstId secondId)
open TypedArrayIndex (Sample Prepared)
open KeyedTable.Read (Reader take datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family raises create binding same finish nat)

abbrev Tokens := Lex.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '<','='::rest => some (.word "<=",2,rest)
  | '<',_ => some (.word "<",1,cs)
  | _,_ => KeyedScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, '/'::'a'::'/'::'g'::cs => do
    let ⟨k,_,_⟩::_ := rev | none
    match k with
    | .lp | .lb | .comma => pure ()
    | _ => none
    scan (pos+4) false (⟨.word "/a/g",pos,line⟩::rev) n cs
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported comparator token"
  else reject "syntax" "unsupported Unicode line separator"


inductive Candidate where
  | scalar (x : Datum)
  | regexp | array | object | symbol | function
  deriving Repr, Lean.ToExpr

inductive Action where
  | bad (copy : Bool) (args : List Candidate)
  | stop (limit : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  input : Column
  op : Action
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : Sample := ⟨p.family,true,false,false,p.input⟩

def candidate : Reader Candidate := fun t => do
  if let some t := take [.word "/a/g"] t then return (.regexp,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some t := take [.lb,.rb] t then return (.array,t)
  if let some t := take [.lc,.rc] t then return (.object,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.function,t)
  let (x,t) ← datum t
  return (.scalar x,t)

def commaList : Nat → Reader (List Candidate)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← candidate t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← commaList n (← take [.comma] t)
    return (x :: xs,t)

def assertions : Nat → Reader (List Candidate)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let t ← take [.word "sample",.dot,.word "sort",.lp] (← take (raises "TypeError") t)
    let (x,t) ← candidate t
    let t ← take [.rp,.semi,.rc,.rp,.semi] t
    let (xs,t) ← assertions n t
    return (x::xs,t)
end JsProof.Test262.TypedSortGate
