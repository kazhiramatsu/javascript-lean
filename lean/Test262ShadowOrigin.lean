import Test262ShadowOriginClaims
import Test262ShadowEffectsRead

/-!
Parse both foreign realm setups, all four method selections and all
expected prototypes or exception constructors. Respect ASI at the unterminated
var declaration and restrict every return statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowOrigin
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow)
open ShadowCall (sameHead expected finish)
open ShadowEffects (lineArrow checkedReturn)

abbrev lex := ShadowEval.lex
def hostName (second : Bool) := if second then "yetAnother" else "other"
def prefixName (second : Bool) := if second then "YetAnother" else "Other"

def alias (second : Bool) (name : String) (suffix : List Lexeme) : List Lexeme :=
  [.word "var",.word (prefixName second ++ name),.eq,.word (hostName second),.dot] ++ suffix ++ [.semi]

def setup (errors second : Bool) : List Lexeme :=
  let realm := alias second "ShadowRealm" [.word "ShadowRealm"]
  let info := if errors then alias second "TypeError" [.word "TypeError"] ++ realm
    else realm ++ alias second "FunctionPrototype" [.word "Function",.dot,.word "prototype"]
  [.word "var",.word (hostName second),.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi] ++ info

def construct : List Lexeme :=
  [.word "var",.word "realm",.eq,.word "Reflect",.dot,.word "construct",.lp,
    .word "OtherShadowRealm",.comma,.lb,.rb,.rp,.semi]

def codeAt (second : Bool) (ts : Tokens) : Option (Tokens × Tokens) := do
  let invocation : List Lexeme := if second then
    [.word "YetAnotherShadowRealm",.dot,.word "prototype",.dot,.word "evaluate",
      .dot,.word "call",.lp,.word "realm",.comma]
    else [.word "realm",.dot,.word "evaluate",.lp]
  let (s,t) ← quoted (← take invocation ts)
  return (← decode s,← take [.rp] t)

def owner (suffix : String) : Tokens → Option (Bool × Tokens)
  | ⟨.word w,_⟩::t =>
    if w = "Other" ++ suffix then some (false,t)
    else if w = "YetAnother" ++ suffix then some (true,t)
    else none
  | _ => none

def throwsFrom (payload : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (foreign,t) ← owner "TypeError" t
  let t ← zeroArrow (← take [.comma] t)
  return (foreign,← message (← take payload t))

def errorBlock (second : Bool) (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let (a,t) ← codeAt second (← take [.lc,.word "let",.word "wrappedFunction",.eq] ts)
  let [] ← take [.lc,.rc] (← zeroArrow a) | none
  let (b,t) ← codeAt second (← take [.semi,.word "let",.word "wrappedFunction2",.eq] t)
  let [] ← take [.word "globalThis"] (← zeroArrow b) | none
  let (x,t) ← throwsFrom [.word "wrappedFunction",.lp,.number 1,.comma,
    .word "globalThis",.rp] (← take [.semi] t)
  let (y,t) ← throwsFrom [.word "wrappedFunction2",.lp,.rp] t
  return (x,y,← take [.rc] t)

def statement : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨tok,true⟩::t => some (⟨tok,true⟩::t)
  | _ => none

def argument (ts : Tokens) : Option (Datum × Tokens) := do
  let (a,t) ← codeAt false (← take [.word "var",.word "checkArgWrapperFn",.eq] ts)
  let u ← lineArrow (← take [.lp,.word "x",.rp] a)
  let u ← checkedReturn (.word "Object") (← take [.lc] u)
  let [] ← take [.dot,.word "getPrototypeOf",.lp,.word "x",.rp,.same,
    .word "Function",.dot,.word "prototype",.rc] u | none
  let t ← zeroArrow (← take (sameHead ++ [.word "checkArgWrapperFn",.lp]) (← statement t))
  let (d,t) ← literal (← take [.lc,.rc,.rp,.comma] t)
  return (d,← message t)

def compareProto (call : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take (sameHead ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "fn"]) ts
  let t ← if call then take [.lp,.rp] t else some t
  let (x,t) ← owner "FunctionPrototype" (← take [.rp,.comma] t)
  return (x,← message t)

def shapeBlock (second : Bool) (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let (body,t) ← codeAt second (← take [.word "var",.word "fn",.eq] ts)
  let u ← checkedReturn .lp (← take [.lc] (← zeroArrow body))
  let u ← lineArrow (← take [.rp] u)
  let u ← checkedReturn (.number 1) (← take [.lc] u)
  let [] ← take [.rc,.rc] u | none
  let (x,t) ← compareProto false (← take [.semi] t)
  let (y,t) ← compareProto true t
  return (x,y,t)

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← ShadowGate.init .evaluate ts
  if let some rest := take (setup true false ++ setup true true ++ construct) t then
    let (a,b,u) ← errorBlock false rest
    let (c,d,[]) ← errorBlock true u | none
    return ⟨kind,.errors,[a,b,c,d]⟩
  let t ← take (setup false false ++ setup false true ++ construct) t
  let (x,t) ← argument t
  let (a,b,t) ← shapeBlock false t
  let (c,d,[]) ← shapeBlock true t | none
  return ⟨kind,.prototype x,[a,b,c,d]⟩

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

end JsProof.Test262.ShadowOrigin
