import Test262TailPositionNames
import Test262TailPositionRead

/-!
The certificate binds the strict Script and the entire pinned iteration helper. The same proof covers every ambient stack without unrolling 100000 abstract transfers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

open TemplateTail (Helper helper helper_iff count)

def succeeds := reached

def Pass (strict : Bool) (aux src : String) :=
  strict = true ∧ Helper aux ∧ ∃ ts p, LexedWith lex strict src ts ∧
    Read.script ts = some (p,[]) ∧ (∀ ks, Execution p count ks)

theorem pass {raw header body aux : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (mode : succeeds strict p = true)
    (harness : helper aux = some count) : Pass strict aux (script strict raw) := by
  obtain ⟨r,route⟩ := reached_iff.mp mode
  cases route.enabled
  exact ⟨rfl,helper_iff.mp harness,ts,p,lexedWith lex bind comment tokens true,
    parse_iff.mp parsed,fun ks => arbitrary route ks (by decide)⟩

theorem replay (ok : Pass strict aux src) :
    helper aux = some count ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      succeeds strict p = true := by
  obtain ⟨rfl,read,ts,p,seen,parsed,ready⟩ := ok
  exact ⟨helper_iff.mpr read,ts,p,seen,parse_iff.mpr parsed,reached_iff.mpr (ready []).route⟩

theorem Pass.fixed (ok : Pass strict aux src) (origin : helper aux = some n) : n = count :=
  Option.some.inj (origin.symm.trans (helper_iff.mpr ok.2.1))

theorem Pass.result (ok : Pass strict aux src) (ks : Stack) :
    ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧ Reached strict p r ∧
      execute p count ks (count+1) = some (.undef,ks) ∧
      execute p count ks count = none ∧
      (∀ m z, Trace p ks (CallTail.begin .self ks count) m z →
        count = m ∧ CallTail.finalState .self ks = z) := by
  obtain ⟨rfl,_,ts,p,seen,parsed,run⟩ := ok
  obtain ⟨r,reached⟩ := (run ks).route
  have yes := (run ks).budget (count+1)
  have no := (run ks).budget count
  rw [ite_eq_left (Nat.lt_succ_self _)] at yes
  rw [ite_eq_right (Nat.lt_irrefl _)] at no
  exact ⟨ts,p,r,seen,parse_iff.mpr parsed,reached,yes,no,fun _ _ other => (run ks).unique other⟩

end JsProof.Test262.TailPosition
