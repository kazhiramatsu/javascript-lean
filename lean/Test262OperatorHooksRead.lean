import Test262OperatorHooksLex
import Test262OperatorHooksProgram

/-!
A closed sequence of one to twelve trials. The catch for an unexpected exception throws on both branches. A diagnostic may contain a repeated operation or an identifier, but every successful path skips it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

namespace Read

def message (binding : Option Literal) (ts : Tokens) : Option Tokens := do
  let t ← start "throw" ts
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← match t with
    | ⟨.plus,_⟩::⟨.lp,_⟩::⟨.word "e",_⟩::⟨.rp,_⟩::u => pure u
    | ⟨.plus,_⟩::⟨.lp,_⟩::u => do
      let (_,_,u) ← expr binding u
      take [.rp] u
    | _ => pure t
  finish (← take [.rp] t)

def failure (binding : Option Literal) (ts : Tokens) : Option Tokens := do
  let t ← message binding (← take [.lc] ts)
  take [.rc] t

def catchOpen := take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp]

def disallow (binding : Option Literal) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "e",.same] (← catchOpen ts)
  let t := (take [.word "~"] t).getD t
  let (_,t) ← textToken t
  let t ← failure binding (← take [.rp] t)
  let t ← failure binding (← take [.word "else"] t)
  take [.rc] t

def caught (binding : Option Literal) (ts : Tokens) : Option (Expect × Tokens) := do
  let t ← catchOpen ts
  let (e,t) ← match t with
    | ⟨.word "e",_⟩::t => do
      let (s,t) ← textToken (← take [.word "!=="] t)
      pure (Expect.caught s,t)
    | _ => do
      let t ← take [.lp,.word "e",.word "instanceof",.word "TypeError",.rp,
        .word "!==",.word "true"] t
      pure (Expect.typeError,t)
  let t ← failure binding (← take [.rp] t)
  pure (e,← take [.rc] t)

def value (ts : Tokens) : Option (Expect × Tokens) :=
  (do
    let (n,t) ← integer (← take [.word "~"] ts)
    pure (.numeric (Unary.apply n .complement),t)) <|> (do
    let (b,t) ← booleanToken ts
    pure (.logical b,t)) <|> (do
    let (n,t) ← integer ts
    pure (.numeric n,t))

def declaration : Tokens → Option (Option Literal × Tokens)
  | ⟨.word "var",_⟩::t => do
    let (o,t) ← literal (← take [.word "object",.eq] t)
    let t ← finish t
    pure (some o,t)
  | ts => some (none,ts)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  let (guarded,t) := match ts with
    | ⟨.word "try",_⟩::⟨.lc,_⟩::t => (true,t)
    | _ => (false,ts)
  let (binding,t) ← declaration t
  match t with
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t =>
    let (o,m,t) ← expr binding t
    let (e,t) ← value (← take [.word "!=="] t)
    let t ← failure binding (← take [.rp] t)
    pure (⟨o,m,e⟩,← if guarded then disallow binding t else some t)
  | _ =>
    guard guarded
    match t with
    | ⟨.lc,_⟩::_ => none
    | _ => pure ()
    let (o,m,t) ← expr binding t
    let t ← message binding (← finish t)
    let (e,t) ← caught binding t
    pure (⟨o,m,e⟩,t)

def rest : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t => do
    let (row,t) ← trial t
    pure (row :: (← rest n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← Read.trial ts
  pure (first :: (← Read.rest 11 t))

end JsProof.Test262.OperatorHooks
