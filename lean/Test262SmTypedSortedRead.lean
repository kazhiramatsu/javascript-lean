import Test262SmTypedSortedSeries
import Test262SmGeneratorSyntaxGoal

/-!
Read both routines, their local and global loop indices, both fill expressions, comparator and diagnostic template. A synthetic template token can only come from an exact traversal through the closing backtick.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open AsyncFromSync (tight numberToken)

/-- This bounded template has precisely two substitutions, no escapes and ASCII chunks. -/
def literal := JsProof.bytes "Mismatch at index=${i}, length=${length}`"

def consume : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | _::_,[] => none
  | c::cs,x::xs => if x = c then consume cs xs else none

theorem consumed {p cs t} : consume p cs = some t ↔ cs = p ++ t := by
  induction p generalizing cs with
  | nil => exact ⟨Option.some.inj,fun h => congrArg some h⟩
  | cons x xs ih =>
    cases cs with
    | nil => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
    | cons y ys =>
      rw [consume,List.cons_append,List.cons.injEq]
      by_cases same : y = x
      · rw [ite_eq_left same,ih];exact ⟨fun h => ⟨same,h⟩,fun h => h.2⟩
      · rw [ite_eq_right same];exact ⟨(fun h => by cases h),fun h => False.elim (same h.1)⟩

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<','<'::_ | '<','='::_ | '<','!'::_ => none
  | '<',rest => some (.symbol (.word "<"),rest)
  | '`',rest => do pure (.symbol (.word "#two-numbers"),← consume literal rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

def loop := take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<"]
def next := take [.semi,.increment,.word "i",.rp]
def indices (ts : Tokens) : Option Tokens := do next (← take [.word "length"] (← loop ts))

def body (name : String) (down : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "function",.word name,.lp,.word "length",.rp,.lc,
    .word "var",.word "array",.eq,.word "new",.word "Int32Array",.lp,.word "length",.rp,.semi] ts
  let t ← take [.word "array",.lb,.word "i",.rb,.eq] (← indices t)
  let t ← take (if down then [.word "length",.minus,.word "i"] else [.word "i",.plus,.number 1]) t
  let t ← tight (← take [.semi,.word "array",.dot,.word "sort",.lp,.lp,.word "x",.comma,.word "y",.rp] t)
  let t ← take [.arrow,.word "x",.minus,.word "y",.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "i",.plus,.number 1,.comma,
    .word "array",.lb,.word "i",.rb,.comma,.word "#two-numbers",.rp,.semi,.rc] (← indices t)
  let (bound,t) ← numberToken (← loop t)
  pure (bound,← take [.word name,.lp,.word "i",.rp,.semi] (← next t))

structure Program where
  ascending : Nat
  descending : Nat
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← body "SortedAscending" false ts
  let (b,[]) ← body "SortedDescending" true t | none
  pure ⟨a,b⟩

end JsProof.Test262.SmTypedSorted
