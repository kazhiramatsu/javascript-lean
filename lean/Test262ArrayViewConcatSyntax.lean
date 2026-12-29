import Test262KeyedScan
import ObjectTypedArray
import ObjectArrayIndex

/-!
Array expressions with numeric remainder. The tokenizer preserves
restricted newlines. The lone % operator never consumes %=.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedArrays (Element)
open Assignments (ascii)
open Arrays (maxLength)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '%','='::_ => none
  | '%',rest => some (.word "%",1,rest)
  | '<','!'::'-'::'-'::_ | '<','='::_ => none
  | '<',rest => some (.word "<",1,rest)
  | '!', '='::'='::rest => some (.word "!==",3,rest)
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
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← punctuation line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported typed concat token"
  else reject "syntax" "unsupported Unicode line separator"

structure Program where
  number : Nat
  expected : Nat
  advertised : Nat
  moduli : List (Option Nat)
  classes : List Element
  feature : Bool
  deriving Repr, Lean.ToExpr

namespace Read

def size : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ maxLength); return (n,t)
  | _ => none

def list (entry : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← entry t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list entry n (← take [.comma] t)
    return (x::xs,t)

def modulus : Reader (Option Nat) := fun t => do
  if let some t := take [.word "false"] t then return (none,t)
  let (p,t) ← size (← take [.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma] t)
  guard (p ≤ 53)
  return (some p,← take [.rp] t)

def ctor : Reader Element := fun t => do
  let (name,t) ← word t
  let e ← match name with
    | "Uint8Array" => some Element.uint8
    | "Uint16Array" => some .uint16
    | "Uint32Array" => some .uint32
    | "Float32Array" => some .float32
    | "Float64Array" => some .float64
    | _ => none
  return (e,t)


def binding (x : String) : Parts := [.word "var",.word x,.eq]
def eq3 : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none
end Read
end JsProof.Test262.ArrayViewConcat
