import Test262BlockLeaveParse
import Test262Reflexivity

/-!
Complete Script verification. Positive results require both independent caller modes and restoration of the caller's active bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockLeave
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open BlockBindings (Binder Literal Atom Expr Event Op Cmd Exit Exec run run_iff restore literal noneCmd sequence)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∀ strict, ∃ v, Effects strict p v

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p g s t u, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      0 < p.probes ∧ Path caller p g s t u ∧
      t.env.active = s.env.active ∧ u.env.active = t.env.active := by
  obtain ⟨ts,p,tokens,parsed,verified⟩ := ok
  obtain ⟨_,g,s,t,u,w,_⟩ := verified caller
  exact ⟨ts,p,g,s,t,u,tokens,(parse_iff.mp parsed).1,(parse_iff.mp parsed).2,w,
    w.cross.frame.scope,w.after.frame.scope⟩

end JsProof.Test262.BlockLeave
