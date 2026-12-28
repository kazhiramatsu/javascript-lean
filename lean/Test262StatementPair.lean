import Test262StatementPairScript

/-!
A complete reader and evaluation certificate for the non-eval forms. A present strict directive may survive all-empty items, which is different from a Script returning undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




theorem Pass.behavior {caller src} (ok : Pass caller src) :
    ∃ ts p v u, LexedWith lex caller src ts ∧ parse ts = some p ∧
      execute caller p = some (v,u) ∧
      (v = none ↔ p.last = .block ∧ p.first.slot = none ∧ caller = false) ∧
      ∃ e t x, prepare (.script caller) p start = some e ∧ p.first.run e = some t ∧
        Produces t p.last x u ∧ v = carry ((Place.script caller).prior p.first) x ∧
        statements (.script caller) p e = some (.normal v,u) := by
  obtain ⟨ts,p,x,y,checked⟩ := ok
  obtain ⟨v,u,ok⟩ := checked caller
  refine ⟨ts,p,v,u,x,y,run_iff.mpr ok,?_,ok.behavior⟩
  rw [ok.empty_iff]
  cases caller <;> simp only [Place.seed,reduceCtorEq]

end JsProof.Test262.StatementPair
