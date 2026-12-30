import Test262OperatorBoxesRun
import Test262OperatorBoxesLex

/-!
Recognize an entire sequence including the failure arms. An else that contains only a second rejection is evaluated on the successful path. Its operand is parsed independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)

namespace Read

def plus (decl : Binding) (ts : Tokens) : Option (Input × Tokens) := do
  let (o,t) ← subject decl (← take [.plus,.lp] ts)
  pure (o,← take [.rp] t)

def appendEmpty (decl : Binding) (ts : Tokens) : Option (Input × Tokens) := do
  let (o,t) ← subject decl ts
  pure (o,← take [.plus,.str []] t)

def condition (decl : Binding) (ts : Tokens) : Option (Row × Tokens) := do
  match ts with
  | ⟨.word "isNaN",_⟩::⟨.lp,_⟩::t =>
    let (o,t) ← plus decl t
    match t with
    | ⟨.rp,_⟩::t =>
      let (b,t) ← booleanToken (← take [.word "!=="] t)
      pure (⟨o,.nan b⟩,t)
    | _ =>
      let (b,t) ← booleanToken (← take [.word "!=="] t)
      pure (⟨o,.inner b⟩,← take [.rp] t)
  | ⟨.number 1,_⟩::⟨.word "/",_⟩::t =>
    let (o,t) ← plus decl t
    let (n,t) ← numeric (← take [.word "!=="] t)
    pure (⟨o,.reciprocal n⟩,t)
  | ⟨.plus,_⟩::_ =>
    let (o,t) ← plus decl ts
    let (n,t) ← numeric (← take [.word "!=="] t)
    pure (⟨o,.plus n⟩,t)
  | _ =>
    let (o,t) ← appendEmpty decl ts
    let (s,t) ← textToken (← take [.word "!=="] t)
    pure (⟨o,.append s⟩,t)

def diagnostic (decl : Binding) (ts : Tokens) : Option Tokens := do
  match ts with
  | ⟨.word "Number",_⟩::⟨.lp,_⟩::t =>
    let (_,t) ← subject decl t
    take [.rp] t
  | ⟨.plus,_⟩::_ => pure (← plus decl ts).2
  | _ => pure (← appendEmpty decl ts).2

def assertion (decl : Binding) (ts : Tokens) : Option (Row × Tokens) := do
  let (r,t) ← condition decl (← take [.word "if",.lp] ts)
  let t ← start "throw" (← take [.rp,.lc] t)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← match t with
    | ⟨.plus,_⟩::⟨.lp,_⟩::t => do
      let t ← diagnostic decl t
      take [.rp] t
    | _ => some t
  pure (r,← take [.rp,.semi,.rc] t)

def pair (ts : Tokens) : Option (Program × Tokens) := do
  let (decl,t) ← declaration ts
  let (r,t) ← assertion decl t
  match t with
  | ⟨.word "else",_⟩::⟨.lc,_⟩::t =>
    let (other,t) ← assertion none t
    pure ([r,other],← take [.rc] t)
  | _ => pure ([r],t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,t => do
    let (rs,t) ← pair t
    pure (rs ++ (← rows n t))
  | 0,_ => none

end Read

def parse (ts : Tokens) : Option Program := do
  let (rs,t) ← Read.pair ts
  pure (rs ++ (← Read.rows 19 t))

end JsProof.Test262.OperatorBoxes
