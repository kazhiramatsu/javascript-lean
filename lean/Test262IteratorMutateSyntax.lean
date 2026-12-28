import Test262IteratorCells
import ObjectArrayEdit
import ObjectArrayWrite

/-!
An array mapper may edit a later index, splice the final item, or
append to an ordinary array-like. The getter variant stores a fresh
counter in the iterator. The reader keeps the two callback arguments,
arrayIndex expression, this argument and all assertions distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorCells (Elements PropertiesList Observation Memory State)
open IteratorCells.Read (binding value declaration Atoms pairs)
open IteratorBuild.Read (small equal expected)
open IteratorMap.Read (copy)

abbrev Tokens := Lex.Tokens

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/','='::_ | '<','<'::'='::_ => none
  | '/',_ => some (.word "/",1,cs)
  | '<','<'::rest => some (.word "<<",2,rest)
  | '+','+'::_ => if line then none else IteratorStream.punctuation line c cs
  | _,_ => IteratorStream.punctuation line c cs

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
    | none => reject "syntax" "unsupported Array.from edit token"
  else reject "syntax" "unsupported Unicode line separator"


inductive Program where
  | added (n : Nat) (source : PropertiesList) (expected : Elements)
  | deleted (control source : Elements) (answer expected : Datum)
  | updated (source : Elements) (write current expected : Datum)
  | identity (source : Elements) (checks : List Observation)
  | counter (expected : Elements) (bound base : Nat) (failNext : Bool)
  deriving Repr, Lean.ToExpr

namespace Read

def index := binding "arrayIndex" ++ [.minus,.decimal 1,.semi]

def start : Atoms := [.word "function",.word "mapFn",.lp,.word "value",.comma,
  .word "index",.rp,.lc]

def ordinal (self : Bool) : Atoms :=
  (if self then [.word "this",.dot] else []) ++ [.word "arrayIndex"]

def beginCall (self : Bool) := index ++ start ++ ordinal self ++ [.word "++",.semi]

def inside (name : String) (self : Bool) (t : Tokens) : Option Tokens := do
  let t ← equal [.word "value"] ([.word name,.lb] ++ ordinal self ++ [.rb]) t
  equal [.word "index"] (ordinal self) t

def length (x : String) : Atoms := [.word x,.dot,.word "length"]

def invoke (source : String) (self fresh : Bool) : Atoms :=
  (if fresh then [.word "var"] else []) ++ [.word "a",.eq] ++ copy ++
    [.word source,.comma,.word "mapFn"] ++ (if self then [.comma,.word "this"] else []) ++
    [.rp,.semi]

def half := length "originalArray" ++ [.word "/",.decimal 2]

def loop (bound : Atoms) : Reader Datum := fun t => do
  let t ← take ([.word "for",.lp,.word "var",.word "j",.eq,.decimal 0,.semi,.word "j",
    .word "<"] ++ bound ++ [.semi,.word "j",.word "++",.rp,.lc]) t
  let (v,t) ← expected [.word "a",.lb,.word "j",.rb] t
  return (v,← take [.rc] t)

def added (ts : Tokens) : Option Program := do
  let (n,t) ← small (← take (index ++ binding "originalLength") ts)
  guard (decide (n ≤ 9))
  let (xs,t) ← pairs 10 (← take ([.semi] ++ binding "obj" ++
    [.lc,.word "length",.colon,.word "originalLength",.comma]) t)
  let (ys,t) ← declaration "array" (← take [.semi] t)
  let t ← inside "obj" false (← take (start ++ ordinal false ++ [.word "++",.semi]) t)
  let t ← take [.word "obj",.lb,.word "originalLength",.plus,.word "arrayIndex",.rb,
    .eq,.decimal 2,.word "*",.word "arrayIndex",.plus,.decimal 1,.semi,.word "return",
    .word "obj",.lb,.word "arrayIndex",.rb,.semi,.rc] t
  let t ← equal (length "a") (length "array") (← take (invoke "obj" false true) t)
  let [] ← IteratorCells.Read.loop "a" "array" t | none
  return .added n xs ys

def deleted (ts : Tokens) : Option Program := do
  let (xs,t) ← declaration "originalArray" ts
  let (ys,t) ← declaration "array" t
  let t ← inside "array" true (← take (binding "a" ++ [.lb,.rb,.semi] ++ beginCall true) t)
  let (v,t) ← value (← take ([.word "array",.dot,.word "splice",.lp] ++ length "array" ++
    [.minus,.decimal 1,.comma,.decimal 1,.rp,.semi,.word "return"]) t)
  let t ← equal (length "a") half (← take ([.semi,.rc] ++ invoke "array" true false) t)
  let (expected,[]) ← loop half t | none
  return .deleted xs ys v expected

end Read
end JsProof.Test262.IteratorMutate
