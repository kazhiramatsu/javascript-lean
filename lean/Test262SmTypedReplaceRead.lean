import Test262SmTypedReplaceGate

/-!
Parse the complete pair of for-of loops. Both use the same literal, even when the first throw is due to conversion at an index outside the valid range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReplace
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)


abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

inductive Index where
  | integer (n : Nat) | half | infinity | nan
  deriving Lean.ToExpr

def Index.read : Index → Number
  | .integer n => .ofNat n
  | .half => .ofBits 0x3fe0000000000000
  | .infinity => .posInfinity
  | .nan => .nan

theorem half_exact : Index.half.read.finiteUnits = some (false,2^1073) := by rfl

structure Operand where
  negative : Bool
  magnitude : Index
  deriving Lean.ToExpr

def Operand.read (a : Operand) : Number :=
  if a.negative then a.magnitude.read.negate else a.magnitude.read

theorem negative_zero : (Operand.mk true (.integer 0)).read = Number.negZero := by rfl

structure Program where
  indices : List Operand
  shared : Nat
  fresh : Nat
  replacement : Nat
  deriving Lean.ToExpr

def unsigned : Tokens → Option (Index × Tokens)
  | ⟨.word "Infinity",_⟩::t => some (.infinity,t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.tenths 0 5,_⟩::t => some (.half,t)
  | ⟨.number n,_⟩::t => some (.integer n,t)
  | _ => none

def arguments : Nat → Tokens → Option (List Operand × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    let (neg,t) := match t with
      | ⟨.minus,_⟩::more => (true,more)
      | _ => (false,t)
    let (x,t) ← unsigned t
    match t with
    | ⟨.rb,_⟩::rest => pure ([⟨neg,x⟩],rest)
    | ⟨.comma,_⟩::more =>
      let (xs,t) ← arguments fuel more
      pure (⟨neg,x⟩::xs,t)
    | _ => none

def decl (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "let",.word "ta",.eq,.word "new",.word "Int32Array",.lp] ts)
  pure (n,← take [.rp,.semi] t)

def loop := take [.word "for",.lp,.word "let",.word "index",.word "of",.word "indices",.rp,.lc]
def boxHead := take [.word "let",.word "value",.eq,.lc,.word "valueOf",.lp,.rp,.lc]
def close := take [.semi,.rc,.rc,.semi]
def invoke := take [.word "ta",.dot,.word "with",.lp,.word "index",.comma,.word "value",.rp]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "class",.word "Err",.lc,.rc,.word "const",.word "indices",.eq,.lb] ts
  let (xs,t) ← arguments 16 t
  let t ← take [.word "throw"] (← boxHead (← take [.semi] t))
  let (a,t) ← decl (← close (← take [.word "new",.word "Err"] (← tight t)))
  let t ← invoke (← throws "Err" (← loop t))
  let (b,t) ← decl (← loop (← take [.comma,.word "Err",.rp,.semi,.rc] t))
  let t ← take [.word "$DETACHBUFFER",.lp,.word "ta",.dot,.word "buffer",
    .rp,.semi,.word "return"] (← boxHead t)
  let (v,t) ← number (← tight t)
  let t ← invoke (← throws "RangeError" (← close t))
  let [] ← take [.rp,.semi,.rc] t | none
  pure ⟨xs,a,b,v⟩

end JsProof.Test262.SmTypedReplace
