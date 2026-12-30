import Test262SmDispatchRead

/-!
Each created pair must have an observation. The first binding is declared, later assignments are plain references. A missing statement delimiter after assignment is accepted only at a valid ASI boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDispatch
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish numberToken textToken)
open SmDelegate (need delegate eqCheck endCheck terminal produced)
open SmShell (Read argument)

def change (ts : Tokens) : Option (Instruction × Tokens) := do
  if let some t := take [.word "delete",.word "GeneratorObjectPrototype",.dot,.word "throw",.semi] ts then
    pure (.replace .absent,t)
  else if let some t := take [.word "inner",.dot,.word "next",.eq] ts then
    let (v,t) ← numberToken (← need [.word "function",.lp,.rp,.lc,.word "return",.lc,.word "value",.colon] t)
    let t ← take [.comma,.word "done",.colon,.word "true",.rc] t
    pure (.patchNext v,← finish (← take [.rc] (← finish t)))
  else
    let ⟨.word target,_⟩::ts := ts | none
    guard (target == "inner" || target == "GeneratorObjectPrototype")
    let ts ← take [.dot,.word "throw",.eq] ts
    if let some t := take [.word "GeneratorObjectPrototype_throw",.semi] ts then
      guard (target == "GeneratorObjectPrototype")
      pure (.replace .builtin,t)
    else
      let t ← need [.word "function",.lp,.word "e",.rp,.lc,.word "return",.lc,.word "value",
        .colon,.word "e",.star,.number 2,.rc,.semi,.rc] ts
      pure (if target = "inner" then .own else .replace .twice,← finish t)

def bindFn (declared : Bool) (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← if declared then some ts else take [.word "var"] ts
  let (v,ts) ← numberToken (← take [.word "outer_throw_42",.eq,.word "GeneratorObjectPrototype_throw",
    .dot,.word "bind",.lp,.word "outer",.comma] ts)
  pure (.bind v,← endCheck ts)

def command (v1 v2 : Nat) (bound : Bool) (ts : Tokens) :=
  pair false v1 v2 ts <|> nextProbe ts <|> compareResult ts <|> compareValue ts <|>
    compareAbrupt ts <|> change ts <|> bindFn bound ts

def commands (v1 v2 : Nat) : Nat → Bool → Bool → Tokens → Option Program
  | _,_,true,[] => some []
  | _,_,false,[] => none
  | 0,_,_,_ => none
  | n+1,bound,checked,ts => do
    let (i,ts) ← command v1 v2 bound ts
    let (bound,checked) ← match i with
      | .create .. => do
        guard checked
        pure (bound,false)
      | .observe .. => some (bound,true)
      | .bind _ => some (true,checked)
      | _ => some (bound,checked)
    pure (i::(← commands v1 v2 n bound checked ts))

def parse (ts : Tokens) : Option Program := do
  let (v1,v2,ts) ← definitions ts
  let (first,ts) ← pair true v1 v2 ts
  pure (first::(← commands v1 v2 96 false false ts))

end JsProof.Test262.SmDispatch
