import Test262ArrayBorrow
import ObjectArrayInsideSet
import ObjectDefineProperty

/-!
One interpolation with an ASCII prefix. Its token is disjoint from
all identifier and string tokens. The closer must immediately follow
the setter variable. The existing scanner handles the remaining grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

abbrev Parts := List KeyedTable.Read.Atom
abbrev Tokens := Lex.Tokens

def template : List Char → Option (List Char × List Char)
  | '$'::'{'::'v'::'}'::'`'::tail => some ([],tail)
  | c::cs => do
    guard (c.isAlphanum || c == ' ' || c == '_')
    let (s,t) ← template cs
    return (c::s,t)
  | [] => none

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  if c = '`' then
    let (s,t) ← template cs
    return (.word (String.ofList ('`'::s)),s.length + 6,t)
  IteratorStream.punctuation line c cs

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
    | none => reject "syntax" "unsupported sort accessor token"
  else reject "syntax" "unsupported Unicode line separator"

theorem template_site (rest : List Char) (line : Bool) :
    atom line '`' ('x'::'$'::'{'::'v'::'}'::'`'::rest) = some (.word "`x",7,rest) := rfl

inductive Observation where
  | field (log : Bool) (index : Option Nat) (v : Datum)
  | member (own : Bool) (name : Text) (expected : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  name : Text
  logged : Text
  read : Datum
  introText : Text
  items : Elements
  assertions : List Observation
  deriving Repr, Lean.ToExpr, DecidableEq
end JsProof.Test262.ArraySortHooks
