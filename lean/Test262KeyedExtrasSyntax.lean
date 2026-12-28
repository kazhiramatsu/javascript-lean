import Test262KeyedRequest
import ObjectKeyedForEach

/-!
Additional insertion observations from ECMA-262 2026. Two template
forms are allowed only as diagnostic text. The scanner records their
sole identifier as a token outside the alphabet of ordinary words.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

open CompoundAccess (plain)

abbrev Tokens := KeyedTable.Tokens

def plainTemplate (c : Char) :=
  32 ≤ c.toNat && c.toNat < 127 && c != '$' && c != '\u0060' && c != '\\'

def diagnostic (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let '$' :: '{' :: rest := cs.dropWhile plainTemplate | none
  let (kind,rest) := match rest with
    | 't' :: 'y' :: 'p' :: 'e' :: 'o' :: 'f' :: ' ' :: r => ("#template-type/",r)
    | r => ("#template/",r)
  let x := String.ofList (rest.takeWhile idPart)
  guard (Realm.available x)
  let '}' :: rest := rest.dropWhile idPart | none
  let '\u0060' :: tail := rest.dropWhile plainTemplate | none
  return (.word (kind ++ x),1+cs.length-tail.length,tail)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '\u0060' then diagnostic cs else KeyedScan.atom line c cs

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
    | none => reject "syntax" "unsupported insertion token"
  else reject "syntax" "unsupported Unicode line separator"


structure Observation where
  expectedValue : Leaf
  expectedKey : Leaf
  deriving Repr, Lean.ToExpr

structure Order where
  setup : List Cmd
  owner : String
  stack : String
  cursor : String
  pops : List Observation
  deriving Repr, Lean.ToExpr

structure Capture where
  inputs : List Datum
  binding : String
  owner : String
  slot : String
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Creation where
  | generated
  | bound (self : String) (result : Datum)
  deriving Repr, Lean.ToExpr

structure Site where
  owner : String
  keyExpr : Leaf
  callback : Creation
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Action where
  | plain (cmd : Cmd)
  | create (site : Site)
  deriving Repr, Lean.ToExpr

structure Invalid where
  owner : String
  inputs : List Datum
  registered : Text
  binding : String
  deriving Repr, Lean.ToExpr

inductive Program where
  | order (p : Order)
  | capture (p : Capture)
  | functionCalls (code : List Action)
  | invalid (p : Invalid)
  deriving Repr, Lean.ToExpr

inductive Use where
  | bare
  | arrays
  | dynamic
  deriving DecidableEq

def Program.modeFor : Program → Use
  | .order _ | .capture _ => .bare
  | .functionCalls _ => .dynamic
  | .invalid _ => .arrays
end JsProof.Test262.KeyedExtras
