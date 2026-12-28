import Test262ForInOrderRead

/-!
The theorem recovers the setup history, the exact emitted key
order and the final heap. The expected arrays never drive iteration.
The separate insert_result postcondition covers the only supported
statement that mutates the target in the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open GeneratorMeta (ascii key num flag str Store)
open JsProof.Values (Text)
open JsProof.Objects.Properties (Fields Applied)
open JsProof.Objects.ForIn (still run Walk budget)
open AsyncFromSync (lexAll)

theorem insert_result {a b c v : Objects.Value} {expected : List Text}
    (ok : Trial.Executed ⟨addition a b c v,expected⟩) :
    expected = first::tail ∧
    evaluate (addition a b c v) = some (expected,inserted a b c v) := by
  obtain ⟨h,t,created,computed⟩ := ok
  have eq : some (before a b c v) = some h := created.computes
  cases eq
  have run : run (act (addition a b c v)) (budget (before a b c v)) (before a b c v)
      (Objects.ForIn.start 0) = some (expected,t) := computed
  obtain ⟨names,after⟩ := (Objects.ForIn.sound run).deterministic (changed_once a b c v).1
  exact ⟨names,after ▸ run⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ ∀ q ∈ p.all, q.Executed

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ p.all ≠ [] ∧
      ∀ q ∈ p.all, q.expected.Nodup ∧ ∃ h t, Prepared (initial q.plan) q.plan.changes h ∧
        Walk (act q.plan) h (Objects.ForIn.start 0) q.expected t ∧
        (q.plan.late = none → t = h ∧ ∀ k, Properties.Enumerates h 0 k ↔
          ∃ name ∈ q.expected, k = .string name) := by
  obtain ⟨ts,p,tokens,parsed,run⟩ := ok
  exact ⟨ts,p,tokens,parsed,List.cons_ne_nil _ _,fun q mem => (run q mem).history⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,run⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr run⟩

end JsProof.Test262.ForInOrder
