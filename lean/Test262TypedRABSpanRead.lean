import Test262TypedRABSpanCoercion

/-!
One lexical loop for each fresh CreateRabForTest receiver. The second
operand may evaluate the same receiver's length. No callback or splice
may be omitted. Return and arrow positions use the restricted lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open KeyedTable.Read (take word number Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Piece where
  fixed : Option Nat
  prior : Option Nat
  edit : Edit
  args : Side
  want : Option (List Datum)
  deriving Lean.ToExpr

structure Program where
  cases : List Piece
  deriving Lean.ToExpr

namespace Read

def view : Reader (String × Option Nat) := fun t => do
  let (label,t) ← word (← take [.word "const"] t)
  let t ← take [.eq,.word "new",.word "ctor",.lp,.word "rab"] t
  match label with
  | "lengthTracking" =>
    let t := (take [.comma,.decimal 0] t).getD t
    return ((label,none),← take [.rp,.semi] t)
  | "fixedLength" =>
    let (count,t) ← nat (← take [.comma,.decimal 0,.comma] t)
    return ((label,some count),← take [.rp,.semi] t)
  | _ => none

def resize : Reader Nat := fun t => do
  let (n,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] t)
  return (n,← take [.rp,.semi] t)

def object : Reader Edit := fun t => do
  let (declaration,t) ← word t
  guard (declaration = "let" ∨ declaration = "const")
  let t ← take [.word "evil",.eq,.lc,.word "valueOf",.colon,.lp,.rp,.arrow,.lc] t
  let (n,t) ← resize t
  let (x,t) ← number (← take [.word "return"] t)
  return (⟨n,x⟩,← take [.semi,.rc,.rc,.semi] t)

def call (label method : String) : Reader Side := fun t => do
  let t ← take [.word label,.dot,.word method,.lp] t
  if let some t := take [.word "evil"] t then
    if let some t := take [.rp] t then return (.first .omitted,t)
    let t ← take [.comma] t
    if let some t := take [.word label,.dot,.word "length",.rp] t then
      return (.first .length,t)
    let (x,t) ← number t
    return (.first (.number x),← take [.rp] t)
  let (x,t) ← number t
  return (.last x,← take [.comma,.word "evil",.rp] t)

def assertion (label method failure : String) : Reader (Side × Option (List Datum)) :=
    fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word failure,
      .comma,.lp,.rp,.arrow,.lc] t then
    let (args,t) ← call label method t
    return ((args,none),← take [.semi,.rc,.rp,.semi] t)
  let t ← take [.word "ToNumbers",.lp] (← compare t)
  let (args,t) ← call label method t
  let (want,t) ← items 9 (← take [.rp,.comma,.lb] t)
  return ((args,some want),← take [.rp,.semi] t)

def one : Reader Piece := fun t => do
  let t ← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] (← take loop t)
  let ((label,fixed),t) ← view t
  let (prior,t) := match resize t with
    | some (n,rest) => (some n,rest)
    | none => (none,t)
  let (a,t) ← object t
  let ((args,want),t) ← assertion label "subarray" "RangeError" t
  return (⟨fixed,prior,a,args,want⟩,← take [.rc] t)

def loops : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (c,t) ← one t
    return c::(← loops fuel t)

end Read

def read (s : String) : Option Piece := do
  let t ← (lexAll s).toOption
  let (c,[]) ← Read.one t | none
  return c

def grouped : List Piece → Option Program
  | [] => none
  | xs => some ⟨xs⟩

def parse (t : Tokens) : Option Program := (Read.loops t.length t).bind grouped
end JsProof.Test262.TypedRABSpan
