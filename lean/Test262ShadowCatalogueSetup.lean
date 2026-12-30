import Test262ShadowCatalogueOutcomes
import Test262ShadowEffectsRead

/-!
Parse the function declarations, apply trap and all five writes. Each row
must reference its own declared name. Reject omitted structural checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCatalogue
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open ShadowCall (sameHead expected)
open ShadowEffects (lineArrow checkedReturn)

abbrev lex := ShadowEval.lex

def setup (ts : Tokens) : Option Unit := do
  let t ← checkedReturn (.number 42) (← take [.word "function",.word "fn",.lp,.rp,.lc] ts)
  let t ← lineArrow (← take [.semi,.rc,.word "globalThis",.dot,.word "arrow",.eq,.word "x"] t)
  let t ← take [.word "x",.star,.number 2,.semi,.word "globalThis",.dot,.word "pFn",.eq,
    .word "new",.word "Proxy",.lp,.word "fn",.comma,.lc,.word "apply",.lp,.rp,.lc,
    .word "pFn",.dot,.word "used",.eq,.number 1,.semi] t
  let t ← checkedReturn (.number 39) t
  let ⟨.word "function",false⟩::t ← take [.semi,.rc,.rc,.rp,.semi,.word "async"] t | none
  let t ← checkedReturn (.number 1) (← take [.word "aFn",.lp,.rp,.lc] t)
  let t ← checkedReturn (.number 1) (← take [.semi,.rc,.word "function",.star,.word "genFn",
    .lp,.rp,.lc] t)
  let t ← take [.semi,.rc] t
  let writes : List Lexeme := ["fn","arrow","pFn","aFn","genFn"].flatMap (fun name =>
    [.word name,.dot,.word "x",.eq,.str (ascii "secrets"),.semi])
  let [] ← take writes t | none

def Kind.name : Kind → String
  | .ordinary => "fn"
  | .arrow => "arrow"
  | .proxied => "pFn"
  | .promise => "aFn"
  | .generator => "genFn"

def Kind.label : Kind → String
  | .ordinary => "wrappedOrdinary"
  | .arrow => "wrappedArrow"
  | .proxied => "wrappedProxied"
  | .promise => "wrappedAsync"
  | .generator => "wrappedGenerator"

structure Probe where
  ty : Datum
  field : Datum
  own : Option Datum
  deriving Repr, Lean.ToExpr, DecidableEq

def enteredAs (k : Kind) (ts : Tokens) : Option (Bool × Datum × Tokens) := do
  let (body,t) ← ShadowCall.declaration k.label ts
  let (via,t) ← if let some [] := take [.word k.name] body then do
      pure (false,← take [.semi] t)
    else do
      let [] ← take [.word k.name] (← zeroArrow body) | none
      pure (true,← take [.lp,.rp,.semi] t)
  let (ty,t) ← expected [.word "typeof",.word k.label] t
  return (via,ty,t)

def enter (via : Bool) (k : Kind) (ts : Tokens) : Option (Datum × Tokens) := do
  let (factory,d,t) ← enteredAs k ts
  guard (factory = via)
  return (d,t)

def hidden (via : Bool) (k : Kind) (ty : Datum) (ts : Tokens) : Option (Probe × Tokens) := do
  let (field,t) ← expected [.word k.label,.dot,.word "x"] ts
  if via then
    let (own,t) ← expected [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp,.word k.label,.comma,.str (ascii "x"),.rp] t
    return (⟨ty,field,some own⟩,t)
  return (⟨ty,field,none⟩,t)

def rejectedAt (via : Bool) (k : Kind) (ts : Tokens) : Option (Probe × Tokens) := do
  let (d,t) ← enter via k ts
  let t ← message (← take [.word k.label,.lp,.rp] (← ShadowGate.arrow "TypeError" t))
  hidden via k d t

def usedAt (ts : Tokens) : Option (Datum × Tokens) := do
  let (code,t) ← evaluation (← take sameHead ts)
  let [] ← take [.word "pFn",.dot,.word "used"] code | none
  let (d,t) ← literal (← take [.comma] t)
  return (d,← message t)

end JsProof.Test262.ShadowCatalogue
