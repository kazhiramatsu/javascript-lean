import Test262TypedCallbackSyntax

/-!
Read the three assertion templates as exact ASCII forms, including
the entire interpolation. They are disjoint from identifier and string
tokens. No evaluation of arbitrary template expressions is modeled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)

abbrev Tokens := Lex.Tokens

def consume : List Char → List Char → Option (List Char)
  | [],xs => some xs
  | _,[] => none
  | x::xs,y::ys => if x = y then consume xs ys else none

theorem consumed {lhs rhs rest : List Char} (hit : consume lhs rhs = some rest) :
    rhs = lhs ++ rest := by
  induction lhs generalizing rhs with
  | nil => cases hit;rfl
  | cons x xs ih =>
    cases rhs with
    | nil => cases hit
    | cons y ys =>
      rw [consume] at hit
      split at hit
      · subst y
        exact congrArg (List.cons x) (ih hit)
      · cases hit

def invalidEntry := "`${value[0]} is not a valid TypedArray`"
def invalidKey := "`${desc} is not a valid TypedArray`"
def detached := "`array has a detached buffer`"

def template (name : String) (src : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let rest ← consume (bytes name) src
  return (.word name,name.utf8ByteSize,rest)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '`' then
    template invalidEntry (c::cs) <|> template invalidKey (c::cs) <|> template detached (c::cs)
  else KeyedScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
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
    | none => reject "syntax" "invalid change method token"
  else reject "syntax" "unsupported Unicode line separator"


inductive Receiver where
  | scalar (d : Datum)
  | array | plain | symbol | prototype | actual
  deriving Repr, Lean.ToExpr

abbrev Table := List (Text × Receiver)

inductive Method where
  | sort | reverse | replace
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  rows : Table
  op : Method
  count : Nat
  size : Nat
  deriving Repr, Lean.ToExpr

def Method.name : Method → String
  | .sort => "toSorted"
  | .reverse => "toReversed"
  | .replace => "with"

def Method.follows : Method → Bool
  | .replace => false
  | _ => true

def receiver : Reader Receiver := fun t => do
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some t := take [.word "Uint8Array",.dot,.word "prototype"] t then return (.prototype,t)
  if let some t := take [.word "new",.word "Uint8Array",.lp,.decimal 0,.rp] t then return (.actual,t)
  if let some t := take [.lb,.decimal 1,.comma,.decimal 2,.comma,.decimal 3,.rb] t then
    return (.array,t)
  if let some t := take [.lc,.decimal 0,.colon,.decimal 1,.comma,.decimal 1,.colon,.decimal 2,.comma] t then
    let t ← take [.decimal 2,.colon,.decimal 3,.comma,.word "length",.colon,.decimal 3,.rc] t
    return (.plain,t)
  let (x,t) ← datum t
  return (.scalar x,t)

def table : Nat → Reader Table
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (label,t) ← text t
    guard (label ≠ ascii "__proto__")
    let (item,t) ← receiver (← take [.colon] t)
    if let some t := take [.rc] t then return ([(label,item)],t)
    let (more,t) ← table n (← take [.comma] t)
    return ((label,item) :: more,t)
end JsProof.Test262.TypedChangeInvalid
