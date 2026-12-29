import Test262ArrayReserveRead

/-!
A closed array-like Script with decimal property names, scalar expressions,
length assignments, method calls, and explicit assertions on a result or
source. Power expressions retain the implementation-dependent operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096

abbrev Tokens := Lex.Tokens
def lexAll := ArrayReserve.lexAll

inductive Atom where
  | literal (d : Datum)
  | power (e : Size)
  deriving Repr, Lean.ToExpr

abbrev Entries := List (Key × Atom)
inductive Initial where
  | object (fields : Entries)
  | proxy (fields : Entries) (length : Size)
  deriving Repr, Lean.ToExpr

def Initial.receiver : Initial → String
  | .object _ => "arrayLike"
  | .proxy .. => "proxy"

inductive Capture where
  | discard | result | value
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Operation where
  | update (m : ArrayUpdate.Method)
  | copied
  deriving Repr, Lean.ToExpr

inductive Probe where
  | source (k : Key)
  | has (k : Key)
  | value
  | resultSize
  deriving Repr, Lean.ToExpr

inductive Command where
  | assign (size : Atom)
  | invoke (op : Operation) (args : List Atom) (capture : Capture)
  | throws (op : Operation) (args : List Atom)
  | check (p : Probe) (value : Atom)
  | compare (xs : List Atom)
  deriving Repr, Lean.ToExpr

def Command.list : Command → Bool
  | .compare _ => true
  | _ => false

structure Script where
  start : Initial
  actions : List Command
  deriving Repr, Lean.ToExpr

namespace Read

def expression : Reader Atom := fun t => do
  if let some (s,t) := ArrayReserve.Read.power t then
    guard (decide (s.power = 53))
    return (.power s,t)
  if let some t := take [.word "Infinity"] t then return (.literal (.number .posInfinity),t)
  let (d,t) ← KeyedTable.Read.datum t
  return (.literal d,t)

def digits : Reader Key := fun t => do
  let (s,t) ← text t
  guard (!s.isEmpty && s.all (fun d => 48 ≤ d && d ≤ 57))
  return (.string s,t)

def data : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [.rc,.semi] t then return ([],u)
    let (k,t) ← (take [.word "length"] t).map (lengthKey,·) <|> digits t
    let (x,t) ← expression (← take [.colon] t)
    if let some u := take [.rc,.semi] t then return ([(k,x)],u)
    let (xs,t) ← data fuel (← take [.comma] t)
    return ((k,x)::xs,t)

def beforeProxy : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take (binding "proxy") t then return ([],u)
    let (k,t) ← digits (← take [.word "array",.lb] t)
    guard (k.arrayIndex.isNone)
    let (x,t) ← expression (← take [.rb,.eq] t)
    let (xs,t) ← beforeProxy fuel (← take [.semi] t)
    return ((k,x)::xs,t)

def start : Reader Initial := fun t => do
  if let some t := take (binding "arrayLike") t then
    let (fields,t) ← data 16 (← take [.lc] t)
    return (.object fields,t)
  let t ← take [.lb,.rb,.semi] (← take (binding "array") t)
  let (xs,t) ← beforeProxy 16 t
  let t ← take [.word "new",.word "Proxy",.lp,.word "array",.comma,.lc] t
  let t ← take [.word "get",.lp,.word "t",.comma,.word "pk",.comma,.word "r",.rp,
    .lc,.word "if",.lp,.word "pk"] t
  let ⟨.equal true false,_,_⟩::t := t | none
  let (.power size,t) ← expression (← take [.str (ascii "length"),.rp,.word "return"] t) | none
  let t ← take [.semi,.word "return",.word "Reflect",.dot,.word "get",.lp,.word "t",
    .comma,.word "pk",.comma,.word "r",.rp,.semi,.rc,.rc,.rp,.semi] t
  return (.proxy xs size,t)

def op : String → Option Operation
  | "pop" => some (.update (.ends .pop))
  | "push" => some (.update (.ends .push))
  | "unshift" => some (.update (.ends .unshift))
  | "splice" => some (.update (.cut .splice))
  | "slice" => some (.update (.cut .slice))
  | "toSpliced" => some .copied
  | _ => none

end Read
end JsProof.Test262.ArrayHigh
