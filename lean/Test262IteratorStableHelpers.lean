import Test262IteratorStableTape

/-!
The reader distinguishes scalar predicates, direct array filtering,
and collectors with fresh lexical arrays. Each public spelling has one
admissible declaration body, including the placement of Number and
ToNumbers, the seed, the reverse step and the mapper's inner checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)


inductive Handler where
  | thirds | even | high | pair | guardedEven
  | collect | right | left | gather
  deriving Repr, Lean.ToExpr, DecidableEq

def Handler.read : String → Option Handler
  | "div3" => some .thirds
  | "even" => some .even
  | "over10" => some .high
  | "isTwoOrFour" => some .pair
  | "isEven" => some .guardedEven
  | "Collect" => some .collect
  | "ReduceCollecting" => some .left
  | "ReduceRightCollecting" => some .right
  | "MapGatherCompare" => some .gather
  | _ => none

def Handler.wrapper : Handler → Option Method
  | .collect => some .forEach
  | .right => some .reduceRight
  | .left => some .reduce
  | .gather => some .map
  | _ => none

def seed := Assignments.ascii "initial value"

namespace Read

def modZero (n : Nat) : List KeyedTable.Read.Atom :=
  [.word "Number",.lp,.word "n",.rp,.word "%",.decimal n,.word "==",.decimal 0]

def condition : Handler → Option (List KeyedTable.Read.Atom)
  | .thirds => some (modZero 3)
  | .even => some (modZero 2)
  | .high => some [.word "Number",.lp,.word "n",.rp,.word ">",.decimal 10]
  | .pair => some [.word "n",.word "==",.decimal 2,.word "||",.word "n",.word "==",.decimal 4]
  | .guardedEven => some ([.word "n",.word "!=",.word "undefined",.word "&&"] ++ modZero 2)
  | _ => none

def borrow (method : String) : List KeyedTable.Read.Atom :=
  [.word "Array",.dot,.word "prototype",.dot,.word method,.dot,.word "call",
   .lp,.word "array",.comma]

def wrapper (method varName : String) (fold reverse : Bool) : List KeyedTable.Read.Atom :=
  [.word "const",.word varName,.eq,.lb,.rb,.semi] ++ borrow method ++
  (if fold then [.lp,.word "acc",.comma,.word "n",.rp] else [.word "n"]) ++
  [.arrow,.lc,.word varName,.dot,.word "push",.lp,.word "n",.rp,.semi,.rc] ++
  (if fold then [.comma,.str seed] else []) ++ [.rp,.semi] ++
  (if reverse then [.word varName,.dot,.word "reverse",.lp,.rp,.semi] else []) ++
  [.word "return",.word "ToNumbers",.lp,.word varName,.rp,.semi]

def isBig (arg : List KeyedTable.Read.Atom) : List KeyedTable.Read.Atom :=
  [.word "if",.lp,.word "typeof"] ++ arg ++
  [.word "==",.str (Assignments.ascii "bigint"),.rp,.lc]

def ith (varName : String) : List KeyedTable.Read.Atom := [.word varName,.lb,.word "i",.rb]

def assertion (one : KeyedTable.Read.Atom) : List KeyedTable.Read.Atom :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ ith "values" ++
  [.plus,one,.comma] ++ ith "newValues" ++ [.rp,.semi]

def gather : List KeyedTable.Read.Atom :=
  [.word "const",.word "values",.eq,.lb,.rb,.semi,
   .word "function",.word "GatherValues",.lp,.word "n",.comma,.word "ix",.rp,.lc,
   .word "assert",.dot,.word "sameValue",.lp,.word "ix",.comma,
   .word "values",.dot,.word "length",.rp,.semi,.word "values",.dot,.word "push",
   .lp,.word "n",.rp,.semi] ++ isBig [.word "n"] ++
  [.word "return",.word "n",.plus,.bigint 1,.semi,.rc,
   .word "return",.word "n",.plus,.decimal 1,.semi,.rc,
   .word "const",.word "newValues",.eq] ++ borrow "map" ++
  [.word "GatherValues",.rp,.semi,.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,
   .semi,.word "i",.word "<",.word "values",.dot,.word "length",.semi,.word "++",
   .word "i",.rp,.lc] ++ isBig (ith "values") ++ assertion (.bigint 1) ++
   [.rc,.word "else",.lc] ++ assertion (.decimal 1) ++ [.rc,.rc,
    .word "return",.word "ToNumbers",.lp,.word "values",.rp,.semi]

def definition : Reader Handler := fun t => do
  let (x,t) ← word (← take [.word "function"] t)
  let f ← Handler.read x
  if let some cond := condition f then
    let t ← take [.lp,.word "n",.rp,.lc,.word "return"] t
    return (f,← take [.semi,.rc] (← take cond t))
  let body ← match f with
    | .collect => some (wrapper "forEach" "forEachValues" false false)
    | .left => some (wrapper "reduce" "reduceValues" true false)
    | .right => some (wrapper "reduceRight" "reduceRightValues" true true)
    | .gather => some gather
    | _ => none
  let t ← take [.lp,.word "array",.rp,.lc] t
  return (f,← take [.rc] (← take body t))

end Read
end JsProof.Test262.IteratorStable
