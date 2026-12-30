import Test262SmClassArrowRead
import NumberPrecision

/-!
Nonoverlapping captured bindings, a conditional object-literal initialization and exact assertion order. Reject return with a LineTerminator before its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStash
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)
open SmClassArrow (Code Closure Live Invoked save call read denied early late)

abbrev lex := SmClassArrow.lex
abbrev scheme := SmClassArrow.scheme
abbrev piece := SmClassArrow.piece

structure Program where
  superArrow : String
  thisArrow : String
  stash : String
  parent : String
  child : String
  prop : Nat
  deriving Lean.ToExpr

def eligible (p : Program) : Bool :=
  decide (p.superArrow ≠ p.thisArrow) &&
  ![p.superArrow,p.thisArrow].contains p.stash &&
  ![p.superArrow,p.thisArrow,p.stash].contains p.parent &&
  ![p.superArrow,p.thisArrow,p.stash,p.parent].contains p.child &&
  decide (p.prop ≤ 2^53)

def baseBody (stash : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.lc,.word "constructor",.lp,.rp,.lc,.word "if",.lp,.bang,.word stash,.rp,
    .word stash,.eq,.lc,.word "prop",.colon] ts
  let (n,t) ← numberToken t
  let t ← tight (← take [.rc,.semi,.word "return"] t)
  pure (n,← take [.word stash,.semi,.rc,.rc] t)

def arrows (parent construct reader : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "extends",.word parent,.lc,.word "constructor",.lp,.rp,.lc,
      .word construct] t
  let t ← SmClassArrow.closure .construct t
  let t ← SmClassArrow.closure .read (← take [.word reader] t)
  take [.rc,.rc] t

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← SmClassArrow.declared ts
  let (g,t) ← SmClassArrow.declared t
  let (stash,t) ← SmClassArrow.declared t
  let (parent,t) ← SmClassArrow.id (← take [.word "class"] t)
  let (n,t) ← baseBody stash t
  let (child,t) ← SmClassArrow.id (← take [.word "class"] t)
  let p : Program := ⟨f,g,stash,parent,child,n⟩
  guard (eligible p)
  let t ← SmClassEval.negative (← arrows parent f g t)
  let t ← take [.arrow,.word "new",.word child,.lp,.rp,.rp,.semi] (← tight t)
  let t ← take [.word f,.lp,.rp,.semi] (← SmClassArrow.throws g t)
  let t ← SmClassArrow.same (← SmClassArrow.throws f t)
  let [] ← take [.word g,.lp,.rp,.comma,.word stash,.rp,.semi] t | none
  pure p

theorem fields {p} (ok : eligible p = true) :
    p.superArrow ≠ p.thisArrow ∧ p.prop ≤ 2^53 := by
  obtain ⟨rest,lim⟩ := Bool.and_eq_true_iff.mp ok
  have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1).1
  exact ⟨of_decide_eq_true hs,of_decide_eq_true lim⟩

end JsProof.Test262.SmClassStash
