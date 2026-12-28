import Test262ForInReturnRead

/-!
The only visited key is the one assigned before the return path
runs. The trace includes the catch or finally event when present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open AsyncFromSync (lexAll)

def profile : ForOf.Profile Program (Outcome ForOf.Counters) :=
  ⟨parse,Program.execute,Program.valid⟩

def check := profile.check
abbrev Pass := ForOf.Pass profile

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ForOf.pass_both (d := profile) bind comment tokens parsed ok strict

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ check p = true :=
  ForOf.Pass.replay ok

theorem checked {strict src} (ok : Pass strict src) :
    ∃ ts p out, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    Trace (act p.place (.num p.value)) [] 1 .undef (initial p.data)
      (Objects.ForIn.start 0) out ∧
    out.keys = [name] ∧ out.exit = .leave (.num p.value) ∧
    out.heap.extra = (entered p.place (({} : ForOf.Counters).put (.text name))).bump ∧
    out.heap.extra.i = 1 ∧
    (Completions.Scalar.num p.value).datum = (Completions.Scalar.num p.expected).datum ∧
    (Completions.Scalar.num 1).datum = (Completions.Scalar.num p.visits).datum := by
  obtain ⟨ts,p,r,lexed,parsed,ran,satisfied⟩ := ok
  exact ⟨ts,p,r,lexed,parsed,Program.correct ran satisfied⟩

end JsProof.Test262.ForInReturn
