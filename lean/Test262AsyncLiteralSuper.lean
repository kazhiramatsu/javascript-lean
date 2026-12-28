import Test262AsyncLiteralSuperJobs

/-!
A complete Script includes the lexical inheritance rules and all reactions. The whole supported language has an exact success criterion established from the operational semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLiteralSuper
def succeeds (strict : Bool) (p : Program) :=
  (prefixRun strict p).any (fun (_,_,_,s) => (driver s p.expected).check 2)

def Effect (strict : Bool) (p : Program) :=
  ∃ l f t s, prefixRun strict p = some (l,f,t,s) ∧ (driver s p.expected).Passes

theorem succeeds_iff {strict p} : succeeds strict p = true ↔ Effect strict p := by
  constructor
  · intro ok
    unfold succeeds at ok
    cases ran : prefixRun strict p with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      obtain ⟨l,f,t,s⟩ := pair
      rw [ran,Option.any_some] at ok
      exact ⟨l,f,t,s,ran,AsyncEdge.Driver.checked (n := 2) ok⟩
  · rintro ⟨l,f,t,s,ran,proof⟩
    rw [succeeds,ran,Option.any_some]
    exact (total s p.expected).check_iff.mpr ((total s p.expected).passes_iff.mp proof)

def check (p : Program) := succeeds false p && succeeds true p
def Effects (p : Program) := ∀ strict, Effect strict p

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

theorem exact_text (p : Program) : Effects p ↔ p.returned = p.expected := by
  constructor
  · intro ok
    obtain ⟨l,f,t,s,run,accepted⟩ := ok false
    exact (precise run).1.symm.trans (valid.mp accepted)
  · intro eq strict
    obtain ⟨l,f,t,ran,_⟩ := invoked strict p
    exact ⟨l,f,t,p.returned,ran,valid.mpr eq⟩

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




theorem Pass.behavior {strict source} (ok : Pass strict source) :
    ∃ ts p l f t u v, LexedWith lex strict source ts ∧ parse ts = some p ∧
      prefixRun strict p = some (l,f,t,p.returned) ∧ Entered p l f t ∧
      Complete p.returned p.expected u v ∧ v.data.checks = [true] ∧
      v.data.reports = [normal] ∧ v.tasks.unhandled = [] ∧
      ∀ fuel, (∃ w, (driver p.returned p.expected).run fuel = some w) ↔ 2 ≤ fuel := by
  obtain ⟨ts,p,lexed,parsed,effects⟩ := ok
  obtain ⟨l,f,t,run,h⟩ := invoked strict p
  obtain ⟨u,v,steps⟩ := complete p.returned p.expected
  have yes : accepts p.returned p.expected = true :=
    (Harness.same_iff _ _).mpr (congrArg Values.Datum.text ((exact_text p).mp effects))
  refine ⟨ts,p,l,f,t,u,v,lexed,parsed,run,h,steps,?_,?_,steps.handled,(total _ _).budget⟩
  all_goals rw [steps.posted,yes]; rfl

end JsProof.Test262.AsyncLiteralSuper
