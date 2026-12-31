import Test262SmTypedFixedChange
import Test262SmTypedFill

/-!
Read all three lengths and every boolean independently. Check each guard's exception constructor, every mutation target and every reference to the loop binding. The class variant detaches exactly the buffer of the super result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)

abbrev lex := SmSuperSpread.lex
abbrev scheme := SmSuperSpread.scheme
abbrev piece := SmSuperSpread.piece

structure Check where
  caught : Bool
  extensible : Bool
  sealed : Bool
  frozen : Bool
  deriving Lean.ToExpr

structure Pair where
  once : Check
  many : Check
  deriving Lean.ToExpr

structure Program where
  empty : Nat
  small : Nat
  large : Nat
  detached : Bool
  sealing : Pair
  freeze : Pair
  prevent : Pair
  deriving Lean.ToExpr

def declaration (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "const",.word name,.eq] ts)
  pure (n,← take [.semi] t)

def derived := take [.word "class",.word "DetachedInt32Array",.word "extends",
  .word "Int32Array",.lc,.word "constructor",.lp,dots,.word "args",.rp,.lc,.word "super",
  .lp,dots,.word "args",.rp,.semi,.word "$DETACHBUFFER",.lp,.word "this",.dot,.word "buffer",
  .rp,.semi,.rc,.rc]

def observe (method : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word method,
    .lp,.word "ta",.rp,.comma] ts
  let (b,t) ← booleanToken t
  pure (b,← take [.rp,.semi] t)

def readCheck (gone loop : Bool) (name : String) (ts : Tokens) : Option (Check × Tokens) := do
  let t ← if loop then take [.word "for",.lp,.word "let",.word "length",.word "of",.lb,
    .word "INLINE_STORAGE",.comma,.word "NON_INLINE_STORAGE",.rb,.rp] ts else some ts
  let t ← take [.lc,.word "let",.word "ta",.eq,.word "new",
    .word (if gone then "DetachedInt32Array" else "Int32Array"),.lp,
    .word (if loop then "length" else "EMPTY"),.rp,.semi] t
  let guarded := throws "TypeError" t
  let t ← take [.word "Object",.dot,.word name,.lp,.word "ta",.rp] (guarded.getD t)
  let t ← if guarded.isSome then take [.rp,.semi] t else take [.semi] t
  let (e,t) ← observe "isExtensible" t
  let (s,t) ← observe "isSealed" t
  let (f,t) ← observe "isFrozen" t
  pure (⟨guarded.isSome,e,s,f⟩,← take [.rc] t)

def both (d : Bool) (name : String) (ts : Tokens) : Option (Pair × Tokens) := do
  let (one,t) ← readCheck d false name ts
  let (more,t) ← readCheck d true name t
  pure (⟨one,more⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← declaration "EMPTY" ts
  let (a,t) ← declaration "INLINE_STORAGE" t
  let (b,t) ← declaration "NON_INLINE_STORAGE" t
  let base := derived t
  let d := base.isSome
  let (sealing,t) ← both d "seal" (base.getD t)
  let (freeze,t) ← both d "freeze" t
  let (prevent,[]) ← both d "preventExtensions" t | none
  pure ⟨n,a,b,d,sealing,freeze,prevent⟩

end JsProof.Test262.SmTypedFixed
