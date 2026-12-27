import Test262AsyncNamedScopeRead
import Test262AsyncNamedScopeFacts

/-!
Strict mode, async harness and permission for direct eval are distinct inputs. Successful checks confirm all three against the complete original Script and its observed execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
def needsEval (p : Program) : Bool := decide (p.site = .directEval)

/-- The replay template receives exactly one Boolean from the fixed
manifest. Both directions of the check are required, so a script which
does not perform direct eval cannot be marked as needing code generation. -/
def check (asyn strict code : Bool) (p : Program) : Bool :=
  decide (p.asynchronous = asyn) && decide (needsEval p = code) &&
    decide (run strict p = some (expectedEvents asyn p.generator strict))

def Pass (asyn strict code : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.asynchronous = asyn ∧ (p.site = .directEval ↔ code = true) ∧
    p.catchError = strict ∧
    run strict p = some (expectedEvents asyn p.generator strict)

theorem checked {asyn strict code p} :
    check asyn strict code p = true ↔
      p.asynchronous = asyn ∧ (p.site = .directEval ↔ code = true) ∧
      p.catchError = strict ∧ run strict p = some (expectedEvents asyn p.generator strict) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨⟨a,e⟩,r⟩
    refine ⟨a,?_,(run_iff.mp r).1,r⟩
    rw [← e,needsEval,decide_eq_true_iff]
  · rintro ⟨a,e,_,r⟩
    refine ⟨⟨a,?_⟩,r⟩
    cases m : code with
    | true =>
      rw [needsEval,decide_eq_true_iff]
      exact e.mpr m
    | false =>
      cases test : needsEval p with
      | false => rfl
      | true =>
        have h := e.mp (of_decide_eq_true test)
        rw [m] at h
        cases h

theorem pass {src header body : String} {ts : Tokens} {p : Program} {asyn strict code}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check asyn strict code p = true) :
    Pass asyn strict code (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,checked.mp ok⟩

theorem Pass.replay {asyn strict code source} (h : Pass asyn strict code source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      check asyn strict code p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,checked.mpr ok⟩

theorem Pass.async_execution {strict code source} (h : Pass true strict code source) :
    ∃ ts p r initial last, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      p.asynchronous = true ∧ (p.site = .directEval ↔ code = true) ∧ p.catchError = strict ∧
      perform strict p.site = some r ∧ prepare p.generator r = some initial ∧
      Execution p.generator strict r (jobs p.generator strict) initial last ∧
      Quiescent last ∧ last.events = expectedEvents true p.generator strict ∧
      ∀ n final, Execution p.generator strict r n initial final →
        n = jobs p.generator strict ∧ final = last := by
  obtain ⟨ts,p,lex,read,asyncMode,allow,caught,_⟩ := h
  obtain ⟨r,initial,last,ran⟩ := async_exact strict p.generator p.site
  exact ⟨ts,p,r,initial,last,lex,read,asyncMode,allow,caught,ran⟩

end JsProof.Test262.AsyncNamedScope
