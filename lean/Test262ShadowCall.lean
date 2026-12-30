import Test262ShadowCallPrograms

/-!
Bind the assertions and all admitted call behavior to the original Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow evaluation)
open GlobalPrimitive (start)

def suite (ts : Tokens) : Option (List Test) := do
  match ts with
  | ⟨.word "const",_⟩::⟨.word "wrappedFunction",_⟩::_ => arguments ts
  | ⟨.word "const",_⟩::⟨.word "proxyCallable",_⟩::_ => return [← proxy ts]
  | ⟨.word "const",_⟩::⟨.word "res",_⟩::_ => return [← sloppy ts]
  | ⟨.word "const",_⟩::⟨.word "wrapped",_⟩::_ => return [← hide ts]
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::_ => repeatedRows result 12 ts
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::⟨.word "typeof",_⟩::_ =>
    repeatedRows shape 12 ts
  | ⟨.word "assert",_⟩::_ => return [← exception ts]
  | ⟨.word "r",_⟩::_ => return [← twice ts]
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← ShadowGate.init .evaluate ts
  return ⟨kind,← suite (← take ShadowGate.setupRealm t)⟩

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

end JsProof.Test262.ShadowCall
