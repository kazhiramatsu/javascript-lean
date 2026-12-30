import Test262SmSuperSpreadRead
import ObjectCallConstruct

/-!
Separate TypeError sites for default constructor calls, the new.target expression in a called function, and attempts to construct primitive strings after evaluating argument lists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassReject
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

abbrev lex := SmSuperSpread.lex
abbrev scheme := SmSuperSpread.scheme
abbrev piece := SmSuperSpread.piece

inductive Program where
  | classes (base derived : String)
  | thunk (name : String)
  | strings (a b c : Text) (n : Nat)
  deriving Lean.ToExpr

def prefixOf := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma]

def given (x : String) (t : Tokens) := do
  take [.word x,.rp,.semi] (← prefixOf t)

def callback (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.lp,.rp] (← prefixOf ts)
  let (s,t) ← textToken (← take [.arrow,.word "new"] (← tight t))
  pure (s,← take [.lp] t)

def endOf := take [.rp,.rp,.semi]

def parse : Tokens → Option Program
  | ⟨.word "class",_⟩::t => do
    let (base,t) ← SmSuperSpread.cls t
    let t ← given base (← take [.lc,.rc] t)
    let (child,t) ← SmSuperSpread.cls (← take [.word "class"] t)
    guard (base != child)
    let [] ← given child (← take [.word "extends",.lp,.word "class",.lc,.rc,.rp,.lc,.rc] t) | none
    pure (.classes base child)
  | ⟨.word "function",_⟩::t => do
    let (name,t) ← SmSuperSpread.cls t
    let t ← take [.lp,.rp,.lc,.word "new",.dot,.word "target",.lp,.rp,.semi,.rc] t
    let [] ← given name t | none
    pure (.thunk name)
  | t => do
    let (a,t) ← callback t
    let (b,t) ← callback (← endOf (← take [SmSuperSpread.dots,.word "Array",.lp,.rp] t))
    let (c,t) ← callback (← endOf t)
    let (n,t) ← SmSuperDispatch.number t
    let [] ← endOf t | none
    pure (.strings a b c n)

def Program.count : Program → Nat
  | .classes .. => 2
  | .thunk .. => 1
  | .strings .. => 3

end JsProof.Test262.SmClassReject
