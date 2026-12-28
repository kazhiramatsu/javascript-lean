import Test262ClassicForTrapTry

/-!
Read the exact handler and the subsequent observations. The checked
source result includes the actual phase of failure, the exact number
of tests, the caught primitive and the surviving store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (tight take textToken)
open ForInGuard (ne bitAnd testError)
open ForOf (smallNumber)

open ClassicForLabel (lex)
open GeneratorMeta (ascii)

def written (ts : Tokens) : Option Guard := do
  let ts ← take [.word "if",.lp,.lp,.word "__in__NotInExpression__",ne] ts
  let (a,ts) ← textToken ts
  let ts ← take [.rp,bitAnd,.lp,.word "__in__NotInExpression__2",ne] ts
  let (b,ts) ← textToken ts
  let ts ← testError [] (← take [.rp,.rp,.lc] ts)
  let ts ← take [.rc,.word "if",.lp,.word "typeof",.word "__in__for",ne,
    .str (ascii "undefined"),.rp,.lc] ts
  let ts ← testError [.plus,.word "typeof",.word "__in__for"] ts
  let [] ← take [.rc] ts | none
  pure (.effects a b)

def post : Code → Tokens → Option Guard
  | .init _ _ (.declare _) _,ts => do
    let ts ← take [.word "undefined"] (← ifName "in_for" ts)
    let [] ← guardEnd "in_for" ts | none
    pure .notReached
  | .init _ _ (.trap _) _,[] | .body ..,[] => some .empty
  | .test ..,ts => written ts
  | .change ..,ts => do
    let (value,ts) ← textToken (← ifName "__in__for" ts)
    let [] ← guardEnd "__in__for" ts | none
    pure (.reached value)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  match spin ts with
  | some p => pure p
  | none =>
    let g := globals ts
    let ts ← take [.word "try",.lc,.word "for",.lp] (g.getD ts)
    let (code,ts) ← if g.isSome then fields ts else ordinary ts
    let (expected,ts) ← textToken (← catchHead (← testError [] ts))
    let guard ← post code (← catchEnd ts)
    pure ⟨code,.text expected,guard⟩

def ResultAt (p : Program) : Prop :=
  ∃ r, ClassicFor.Execution p.code.loop [] p.code.cost {} r ∧ r.phase = p.code.stage ∧
    catchValue r = some (p.code.reason,p.code.store) ∧
    Harness.strict p.code.reason.datum p.expected.datum = true ∧
    p.guard.Holds p.code.store

theorem result_iff {p} : check p = true ↔ ResultAt p := by
  rw [check,Bool.and_eq_true,guards]
  exact ⟨fun h => ⟨_,complete p.code,rfl,caught p.code,h⟩,fun ⟨_,_,_,_,h⟩ => h⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ResultAt p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,result_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true ∧ Observed p := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  have yes := result_iff.mpr result
  exact ⟨ts,p,lexed,parsed,yes,check_iff.mp yes⟩

end JsProof.Test262.ClassicForTrap
