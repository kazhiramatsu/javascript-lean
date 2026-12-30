import Test262SmSuperDispatchChange

/-!
Two super calls, one containing an actual mutation and the other evaluating a throwing call before capability validation. Bind every declaration to its uses and enforce restricted line breaks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOrder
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
open SmSuperDispatch (Plan Error Arguments Changed update update_iff sin ops lookup)
open FunctionNew (ordinary)

abbrev lex := SmClassEval.lex
abbrev scheme := SmClassEval.scheme
abbrev piece := SmClassEval.piece

structure Program where
  parent : String
  switched : String
  error : String
  guarded : String
  thrower : String
  deriving Lean.ToExpr

def fresh (p : Program) : Bool :=
  ![p.parent].contains p.switched && ![p.parent,p.switched].contains p.error &&
  ![p.parent,p.switched,p.error].contains p.guarded &&
  ![p.parent,p.switched,p.error,p.guarded].contains p.thrower

def name : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::t => do guard (Classes.Derived.eligible x);pure (x,t)
  | _ => none

def declaration (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "function"] ts)
  pure (x,← take [.lp,.rp,.lc,.rc] t)

def header (parent : String) (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "class"] t)
  let t ← take [.word "extends",.word parent,.lc,.word "constructor",.lp,.rp,.lc] t
  pure (x,t)

def parse (ts : Tokens) : Option Program := do
  let (parent,t) ← declaration ts
  let (switched,t) ← header parent t
  let t ← take [.word "super",.lp,.word "Object",.dot,.word "setPrototypeOf",.lp,
    .word switched,.comma,.word "null",.rp,.rp,.semi,.rc,.rc] t
  let t ← take [.word "new",.word switched,.lp,.rp,.semi] t
  let (error,t) ← declaration t
  let (guarded,t) ← header parent t
  let (thrower,t) ← name (← take [.word "function"] t)
  let p := Program.mk parent switched error guarded thrower
  guard (fresh p)
  let t ← take [.word "new",.word error,.lp,.rp,.semi,.rc]
    (← tight (← take [.lp,.rp,.lc,.word "throw"] t))
  let t ← take [.word "super",.lp,.word thrower,.lp,.rp,.rp,.semi,.rc,.rc] t
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word guarded,.comma,
    .word "Math",.dot,.word "sin",.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.lp,.rp] t
  let [] ← take [.arrow,.word "new",.word guarded,.lp,.rp,.rp,.semi] (← tight t) | none
  pure p

end JsProof.Test262.SmSuperOrder
