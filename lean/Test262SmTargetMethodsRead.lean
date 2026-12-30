import Test262SmTargetCall

/-!
Retain literal, class, and static members separately, linking loop receiver names and argument positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

abbrev lex := SmTargetCall.lex

structure Members where
  method : String
  accessor : String
  methodValue : Nat
  setterValue : Nat
  deriving Lean.ToExpr

structure Group where
  body : Members
  argument : Nat
  assigned : Nat
  deriving Lean.ToExpr

structure Program where
  klass : String
  literal : Group
  protoGroup : Group
  statics : Group
  count : Nat
  deriving Lean.ToExpr

def check (name : String) (t : Tokens) : Option Tokens := do
  finish (← take [.comma,.word name,.rp] (← target (← same t)))

def unary (t : Tokens) : Option (String × Nat × Tokens) := do
  let (name,t) ← cls t
  let (param,t) ← cls (← take [.lp] t)
  let t ← same (← take [.rp,.lc] t)
  let (n,t) ← number (← take [.word param,.comma] t)
  let t ← check "undefined" (← finish (← take [.rp] t))
  pure (name,n,← take [.rc] t)

def members (literal statics : Bool) (t : Tokens) : Option (Members × Tokens) := do
  let lead := if statics then [.word "static"] else ([] : List Lexeme)
  let sep := if literal then [Lexeme.comma] else []
  let (f,first,t) ← unary (← take lead t)
  let (a,t) ← cls (← take (sep ++ lead ++ [.word "get"]) t)
  let t ← check "undefined" (← take [.lp,.rp,.lc] t)
  let (b,last,t) ← unary (← take ([.rc] ++ sep ++ lead ++ [.word "set"]) t)
  guard (a == b && a != f)
  guard (literal || (a != "constructor" && f != "constructor"))
  guard (!statics || (a != "prototype" && f != "prototype"))
  pure (⟨f,a,first,last⟩,t)

def repeatOn (bound : String × Nat) (recv : String) (t : Tokens) : Option Tokens := do
  let (_,u) ← loopHead (some bound) [recv] t
  pure u

def exercise (m : Members) (bound : String × Nat) (recv : String) (t : Tokens) :
    Option (Group × Tokens) := do
  let call := repeatOn bound recv
  let t ← take [.word recv,.dot,.word m.method,.lp] (← call t)
  let (x,t) ← number t
  let t ← call (← finish (← take [.rp] t))
  let t ← finish (← take [.word recv,.dot,.word m.accessor] t)
  let (y,t) ← number (← take [.word recv,.dot,.word m.accessor,.eq] (← call t))
  pure (⟨m,x,y⟩,← finish t)

def parse (t : Tokens) : Option Program := do
  let (obj,t) ← cls (← take [.word "let"] t)
  let (literal,t) ← members true false (← take [.eq,.lc] t)
  let (k,t) ← cls (← take [.word "class"] (← finish (← take [.rc] t)))
  guard (obj != k)
  let t ← check k (← take [.lc,.word "constructor",.lp,.rp,.lc] t)
  let (protoGroup,t) ← members false false (← take [.rc] t)
  let (statics,t) ← members false true t
  let (n,c,t) ← counter (← take [.rc] t)
  guard (n != obj && n != k)
  let (a,t) ← exercise literal (n,c) obj t
  let (b,t) ← exercise statics (n,c) k t
  let construct := fun ts => do finish (← take [.word "new",.word k,.lp,.rp] ts)
  let t ← construct (← repeatOn (n,c) k t)
  let (self,t) ← cls (← take [.word "let"] t)
  guard (self != k && self != n && self != obj)
  let (d,[]) ← exercise protoGroup (n,c) self (← construct (← take [.eq] t)) | none
  pure ⟨k,a,d,b,c⟩

end JsProof.Test262.SmTargetMethods
