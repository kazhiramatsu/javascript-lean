import Test262AnnexClosureObservation

/-!
Check every statement in the selected and unselected arms, including sequential assignment order. Require a literal return on the same syntactic line as return. The procedure captures the outer f into its Script alias before the first call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Text)
open AsyncFromSync (take textToken start)
open AnnexEval (Reader Form)
open AnnexBinding (numeric)

def declaration : Reader (Nat × Text) := fun ts => do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  let (n,t) ← numeric [.word "f"] (← AnnexBinding.capture "initialBV" t)
  let (r,t) ← textToken (← start "return" (← AnnexBinding.capture "currentBV" t))
  pure ((n,r),← take [.semi,.rc] t)

def dummy : List Lexeme := [.word "function",.word "_f",.lp,.rp,.lc,.rc]

def opening : Form → List Lexeme
  | .block => [.lc]
  | .bothLeft | .leftEmpty | .leftSingle => [.word "if",.lp,.word "true",.rp]
  | .bothRight => [.word "if",.lp,.word "false",.rp] ++ dummy ++ [.word "else"]
  | .rightEmpty => [.word "if",.lp,.word "false",.rp,.semi,.word "else"]
  | .selectedCase => [.word "switch",.lp,.number 1,.rp,.lc,.word "case",.number 1,.colon]
  | .fallback => [.word "switch",.lp,.number 1,.rp,.lc,.word "default",.colon]

def closing : Form → List Lexeme
  | .block | .selectedCase | .fallback => [.rc]
  | .bothLeft => .word "else" :: dummy
  | .leftEmpty => [.word "else",.semi]
  | _ => []

def branchWith {A : Type} (r : Reader A) (form : Form) : Reader (Form × A) :=
  fun ts => do
    let (result,t) ← r (← take (opening form) ts)
    pure ((form,result),← take (closing form) t)

/-- The no-else case cannot consume an else token. -/
def branch : Reader (Form × Nat × Text) := fun ts =>
  let attempt := fun f => branchWith declaration f ts
  attempt .block <|> attempt .bothLeft <|> attempt .bothRight <|> attempt .leftEmpty <|>
    attempt .rightEmpty <|> attempt .selectedCase <|> attempt .fallback <|> attempt .leftSingle

def bodyRead (route : AnnexEval.Route) : Reader Code := fun ts => do
  let ((form,n,r),t) ← branch ts
  let t ← match route with
    | .procedure => take [.word "f",.lp,.rp,.semi] (← AnnexBinding.capture "varBinding" t)
    | _ => pure t
  pure (⟨form,n,r⟩,t)

end JsProof.Test262.AnnexClosure
