import Test262SmClassEnvironmentsLex

/-!
Class declarations and named class expressions use separate syntactic paths. Read both comparisons and their expected operands, the formal and actual arguments, both static methods, the outer write and the saved constructor call. Reject global redeclaration, unconsumed input and line breaks immediately after throw and return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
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

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def beginReturn (t : Tokens) : Option Tokens := do tight (← take [.word "return"] t)
def test := take [.word "test",.lp,.rp,.lc]
def expressionStart (t : Tokens) := do take [.word "new"] (← same t)
def expressionEnd := take [.lp,.rp,.dot,.word "test",.lp]
def classEnd (t : Tokens) := do take [.rc,.rc] (← finish t)
def lineEnd (t : Tokens) := do finish (← take [.rp] t)

def compareBody (t : Tokens) : Option ((String × String × String) × Tokens) := do
  let (inner,t) ← beginClass t
  let (a,t) ← cls (← beginReturn (← test t))
  let (b,t) ← cls (← take [.same] t)
  pure ((inner,a,b),← classEnd t)

def nesting (expression : Bool) (t : Tokens) : Option (Nested × Tokens) := do
  let (outer,t) ← beginClass (← if expression then expressionStart t else some t)
  let t ← test t
  let t ← if expression then do take [.word "new"] (← beginReturn t) else some t
  let ((inner,a,b),t) ← compareBody t
  let t ← if expression then expressionEnd t else do call inner (← beginReturn t)
  let t ← classEnd (← take [.rp] t)
  let t ← if expression then expressionEnd t else do call outer (← same t)
  let (want,t) ← booleanToken (← take [.rp,.comma] t)
  pure (⟨outer,inner,a,b,want⟩,← lineEnd t)

def parameter (expression : Bool) (t : Tokens) : Option (Parameter × Tokens) := do
  let (name,t) ← beginClass (← if expression then expressionStart t else some t)
  let (formal,t) ← cls (← take [.word "test",.lp] t)
  let (use,t) ← cls (← beginReturn (← take [.rp,.lc] t))
  let t ← classEnd t
  let t ← if expression then expressionEnd t else do call name (← same t)
  let (arg,t) ← number t
  let (want,t) ← number (← take [.rp,.comma] t)
  pure (⟨name,formal,use,arg,want⟩,← lineEnd t)

def pair {α : Type} (read : Bool → Tokens → Option (α × Tokens)) (t : Tokens) :
    Option ((α × α) × Tokens) := do
  let (a,t) ← read false (← take [.lc] t)
  let (b,t) ← read true t
  pure ((a,b),← take [.rc] t)

def staticBody := take [.word "static",.word "method",.lp,.rp,.lc]

def shadow (t : Tokens) : Option (Shadow × Tokens) := do
  let (existing,t) ← beginClass t
  let t ← tight (← take [.word "throw"] (← staticBody t))
  let (message,t) ← textToken (← take [.word "new",.word "Error",.lp] t)
  let (name,t) ← beginClass (← expressionStart (← classEnd (← take [.rp] t)))
  let (value,t) ← number (← beginReturn (← staticBody t))
  let t ← take [.rc] (← finish t)
  let (used,t) ← cls (← beginReturn (← test ((take [.semi] t).getD t)))
  let t ← classEnd (← take [.dot,.word "method",.lp,.rp] t)
  let (want,t) ← number (← take [.rp,.comma] (← expressionEnd t))
  pure (⟨existing,message,name,value,used,want⟩,← lineEnd t)

def aliasing (t : Tokens) : Option Alias := do
  let (saved,t) ← cls (← take [.lc,.word "let"] t)
  let (name,t) ← beginClass (← finish t)
  guard (name != saved)
  let t ← same (← take [.word "f",.lp,.rp,.lc] t)
  let t ← take [.word name,.comma,.word saved,.rp] t
  let t ← classEnd t
  let t ← finish (← take [.word saved,.eq,.word name] t)
  let (value,t) ← number (← take [.word name,.eq] t)
  let (want,t) ← number (← take [.word name,.comma] (← same (← finish t)))
  let t ← lineEnd t
  let t ← finish (← take [.word "new",.word saved,.lp,.rp,.dot,.word "f",.lp,.rp] t)
  let [] ← take [.rc] t | none
  pure ⟨name,saved,value,want⟩

def parse (t : Tokens) : Option Program := do
  let (a,t) ← loop t
  let (b,t) ← loop (← take [.lc] t)
  let (d,t) ← hazard (← take [.rc] t)
  let (e,t) ← hazard t
  let (nested,t) ← pair nesting t
  let (params,t) ← pair parameter t
  let (s,t) ← shadow t
  guard (s.existing != a.left.name)
  pure ⟨a,b,d,e,nested,params,s,← aliasing t⟩

end JsProof.Test262.SmClassEnvironments
