import Test262ShadowEffectsRead

/-!
Bind the curried and proxy call programs, the function bodies and
actual assertion expressions to the original Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open ShadowCall (declaration sameHead expected finish)
open GlobalPrimitive (start)

def initialized (name : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let (x,t) ← literal (← take [.word "const",.word name,.eq,.word "wrapped",.lp] ts)
  return (x,← take [.rp,.semi] t)

def applying (name : String) (ts : Tokens) : Option (Datum × Datum × Tokens) := do
  let (x,t) ← literal (← take (sameHead ++ [.word name,.lp]) ts)
  let (y,t) ← literal (← take [.rp,.comma] t)
  return (x,y,← finish t)

def nested (body t : Tokens) : Option Trace := do
  let u ← lineArrow (← take [.word "x"] body)
  let u ← lineArrow (← take [.word "y"] u)
  let [] ← take [.word "x",.star,.word "y"] u | none
  let (a,t) ← initialized "nestedWrapped" t
  let (b,t) ← initialized "otherNestedWrapped" t
  let (right,y,t) ← applying "otherNestedWrapped" t
  let (left,x,t) ← applying "nestedWrapped" t
  let [] ← message (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "nestedWrapped",.comma,.word "otherNestedWrapped"] t) | none
  return .curry ⟨a,b,right,y,left,x⟩

def trapping (body t : Tokens) : Option Trace := do
  let body ← checkedReturn (.number 1) (← take [.lc] (← zeroArrow body))
  let [] ← take [.semi,.rc,.semi] body | none
  let t ← take [.word "const",.word "secretObj",.eq,.lc,.word "x",.colon,.number 2,.rc,
    .semi,.word "let",.word "received",.semi,.word "const",.word "proxiedWrapped",.eq,
    .word "new",.word "Proxy",.lp,.word "wrapped",.comma,.lc,.word "apply",.lp,
    .word "target",.comma,.word "_",.comma,.word "args",.rp,.lc] t
  let t ← take (sameHead ++ [.word "target",.comma,.word "wrapped",.rp,.semi,
    .word "received",.eq,.word "args",.semi]) t
  let t ← checkedReturn (.word "target") t
  let t ← take [.lp,.lc,.word "x",.colon,.number 1,.rc,.rp,.semi,.rc,.rc,.rp,.semi] t
  let t ← ShadowGate.arrow "TypeError" t
  let t ← message (← take [.word "proxiedWrapped",.lp,.word "secretObj",.rp] t)
  let t ← message (← take (sameHead ++ [.word "received",.lb,.number 0,.rb,
    .comma,.word "secretObj"]) t)
  let (d,[]) ← expected [.word "received",.dot,.word "length"] t | none
  return .proxy d

def row (ts : Tokens) : Option Trace := do
  if let some _ := take [.word "let"] ts then return ← scopes ts
  if let some _ := take [.word "const",.word "blueFn"] ts then return ← passed ts
  let (body,t) ← declaration "wrapped" ts
  let t ← take [.semi] t
  nested body t <|> trapping body t

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← ShadowGate.init .evaluate ts
  return ⟨kind,← row (← take ShadowGate.setupRealm t)⟩

def Pass (helper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed helper p

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.ShadowEffects
