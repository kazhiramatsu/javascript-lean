import Test262IteratorAttemptSyntax

/-!
The identifier profile keeps callback locals, shared variables
and expected arrays disjoint. A chain of two assignment expressions
records its inner binding before its outer one. No alias can be
mutated after these literal arrays have been created.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

namespace Read

def names : Nat → Reader (List String)
  | 0,_ => none
  | fuel+1,t => do
    let (name,t) ← word t
    if let some t := take [.comma] t then
      let (xs,t) ← names fuel t
      return (name::xs,t)
    return ([name],t)

def layout (xs : List String) : Option Layout := do
  let x :: _ := xs | none
  let l : Layout := match x with
    | "expectedPrevs" => .fold
    | "expectedPrevsShrink" => .separate
    | "finalElement" | "secondElement" | "finalResult" => .basic (some x)
    | _ => .basic none
  guard (xs == l.declared)
  return l

def testResize := take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
  .word "ArrayBuffer",.dot,.word "prototype",.dot,.word "resize",.comma]

def setup : Reader Setup := fun t => do
  let (kind,t) ← match testResize t with
    | none => some (none,t)
    | some t => do
      let (s,t) ← text t
      pure (some s,← take [.rp,.semi] t)
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word "TA",.rp,.lc,.word "var",.word "BPE",.eq,.word "TA",.dot,
    .word "BYTES_PER_ELEMENT",.semi,.word "var",.word "buffer",.eq,.word "new",
    .word "ArrayBuffer",.lp,.word "BPE",.word "*",.decimal 3,.comma,.lc,
    .word "maxByteLength",.colon,.word "BPE",.word "*"] t
  let (limit,t) ← nat t
  let (xs,t) ← names 9 (← take [.rc,.rp,.semi,.word "var",.word "sample",.eq,
    .word "new",.word "TA",.lp,.word "buffer",.rp,.semi,.word "var"] t)
  let (xs,t) ← if xs.head? == some "expectedPrevsShrink" then do
      let (ys,t) ← names 4 (← take [.semi,.word "var"] t)
      pure (xs ++ ys,t)
    else some (xs,t)
  let l ← layout xs
  let (ys,t) ← names 5 (← take [.semi,.word "var"] t)
  guard (ys == l.names ++ ["result"])
  return (⟨kind,limit,l⟩,← take [.semi] t)

def leaf (marker : Option String) : Reader Leaf := fun t => do
  if let some t := take [.word "sample"] t then return (.receiver,t)
  if let some name := marker then
    if let some t := take [.word name] t then return (.marker,t)
  let (d,t) ← datum t
  return (.scalar d,t)

def items (marker : Option String) : Nat → Reader (List Leaf)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← leaf marker t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← items marker fuel (← take [.comma] t)
    return (x::xs,t)

def writes : List String → List String → Reader (List (String × List Leaf))
  | [],[],t => some ([],t)
  | [],_::_,_ => none
  | x::xs,ys,t => do
    let t ← take [.word x,.eq] t
    let (more,t) ← match ys with
      | [] => some ([],t)
      | y::rest => do pure (rest,← take [.word y,.eq] t)
    let (values,t) ← items none 5 (← take [.lb] t)
    let (tail,t) ← writes xs more (← take [.semi] t)
    let updates := (x,values)::tail
    match ys with
    | [] => return (updates,t)
    | y::_ => return ((y,values)::updates,t)

def assignments (l : Layout) (grow chain : Bool) : Reader (Option Assignments) := fun t => do
  if grow then return (none,t)
  let (value,t) ← match l.markerName with
    | none => some (none,t)
    | some x => do
      let (d,t) ← datum (← take [.word x,.eq] t)
      pure (some d,← take [.semi] t)
  let (bindings,t) ← if l = .separate && chain then
      writes (l.expected false) (l.expected true) t
    else
      writes (l.declared.drop l.markerName.toList.length) [] t
  return (some ⟨value,bindings⟩,t)

end Read
end JsProof.Test262.IteratorAttempt
