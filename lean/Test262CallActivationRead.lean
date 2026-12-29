import Test262CallActivationDeclarations

/-!
Complete syntax of the independent sequential and recursive calls. Their declaration order, nested branches and final read of y are part of the input contract. The bare-call case also checks the diagnostic expression inside the unexecuted branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

open AsyncFromSync (take start textToken)

def assignLocal (n : Nat) := take [.lc,.word "x",.eq,.number n,.semi,.rc]

def update (ts : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "x",.same,.word "undefined",.rp] ts
  assignLocal 1 (← take [.word "else"] (← assignLocal 0 t))

def sequential (ts : Tokens) : Option Tokens := do
  let t ← update (← take [.rp,.lc,.word "var",.word "x",.semi] ts)
  let t ← take [.word "x",.semi,.rc] (← start "return" t)
  let t ← take [.word "y",.eq,.word "f",.lp,.rp,.semi] t
  take [.word "y",.eq,.word "f",.lp,.rp,.semi] t

def recursive (ts : Tokens) : Option Tokens := do
  let t ← take [.word "a",.rp,.lc,.word "var",.word "x",.semi] ts
  let t ← start "return" (← take [.word "if",.lp,.word "a",.same,.number 1,.rp] t)
  let t ← update (← take [.word "x",.semi,.word "else",.lc] t)
  let t ← take [.word "f",.lp,.number 1,.rp,.semi,.rc,.rc] (← start "return" t)
  take [.word "y",.eq,.word "f",.lp,.number 0,.rp,.semi] t

def repeatCalls : Reader Program := fun ts => do
  let t ← take [.word "var",.word "y",.semi,.word "function",.word "f",.lp] ts
  let (op,value,t) ← match t with
    | ⟨.rp,_⟩::_ => do pure (Scenario.consecutive,Lexeme.number 0,← sequential t)
    | _ => do pure (Scenario.recursive,Lexeme.word "undefined",← recursive t)
  let t ← take [.word "if",.lp,.bang,.lp,.word "y",.same,value] t
  pure (.isolated op,← Shape.guarded.close t)

def bare : Reader Program := fun ts => do
  let t ← take [.word "var",.word "that",.eq,.lp,.word "function",.lp,.rp,.lc] ts
  let t ← take [.word "this",.semi,.rc,.rp,.lp,.rp,.semi] (← start "return" t)
  let t ← take [.word "if",.lp,.word "that",.word "!==",.word "undefined",.rp,.lc] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← start "throw" t)
  let (_,t) ← textToken t
  pure (.isolated .unbound,← take [.plus,.word "that",.rp,.semi,.rc] t)

def readProgram (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "that",_⟩::_ => bare ts
  | ⟨.word "var",_⟩::_ => repeatCalls ts
  | _ => declarations ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.CallActivation
