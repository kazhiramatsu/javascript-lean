import Test262ShadowRouteCheck

/-!
Identify the direct and bridged cases by the complete declarations,
assignments, calls and comparison sequence. Every observation is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowRoute
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow)
open ShadowCall (sameHead expected)
open ShadowEffects (lineArrow)

def counterScript (nested : Bool) (ts : Tokens) : Option Program := do
  let t ← if nested then take (create "realm1") ts else ne "realm1" "realm2" ts
  let (setup,t) ← action false false (← take [.word "const",.word "r1wrapped",.eq] t)
  let .create .bump ← interpret true setup | none
  let t ← if nested then bridgeSetup t else some t
  let (install,t) ← action true nested (← take [.word "const",.word "r2wrapper",.eq] t)
  let t ← take [.word "const",.word "rewrapped",.eq,.word "r2wrapper",.lp,
    .word "r1wrapped",.rp,.semi] t
  let t ← ne "rewrapped" "r1wrapped" t
  let (query,t) ← action true nested (← take [.word "const",.word "r2wrapped",.eq] t)
  let t ← ne "r2wrapped" "r1wrapped" t
  let t ← ne "r2wrapped" "rewrapped" t
  let (a,t) ← firstView true t
  let (b,t) ← expected [.word "r2wrapped",.lp,.rp] t
  let (c,t) ← firstView true t
  let (d,t) ← expected [.word "rewrapped",.lp,.rp] t
  let (e,t) ← firstView true t
  let (last,f,t) ← snapshot true nested t
  let (g,[]) ← expected (global "count") t | none
  return .counter nested ⟨install,query,last⟩ [a,b,c,d,e,f,g]

def reading (ts : Tokens) : Option (Text × List Datum × Tokens) := do
  let (a,t) ← expected (global "myValue") ts
  let (b,t) ← firstView false t
  let (s,c,t) ← snapshot true true t
  return (s,[a,b,c],t)

def values (ts : Tokens) : Option Program := do
  let (a,t) ← string (← take (global "myValue" ++ [.eq]) ts)
  let (rawB,t) ← action false false (← take ([.semi] ++ create "realm1") t)
  let .write b ← interpret false rawB | none
  let (rawC,t) ← action true true (← bridgeSetup t)
  let .write c ← interpret false rawC | none
  let (s,before,t) ← reading t
  let (rawD,t) ← action false false t
  let .write d ← interpret false rawD | none
  let (u,after,[]) ← reading t | none
  return .values ⟨rawC,s,u⟩ (.text a) b c d before after

def parse (ts : Tokens) : Option Program := do
  let init := global "count" ++ [.eq,.number 0,.semi]
  if let some t := take (create "realm1" ++ create "realm2" ++ init) ts then
    return ← counterScript false t
  let (kind,t) ← ShadowGate.init .evaluate ts
  guard (kind = ascii "function")
  if let some u := take init t then return ← counterScript true u
  values t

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

end JsProof.Test262.ShadowRoute
