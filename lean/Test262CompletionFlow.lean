import Test262CompletionFlowRefine

/-!
Source-level result. Every successful file retains the full
observation sequence and final binding environment at all greater
nesting and loop budgets. The restricted with profile cannot establish
a strict-mode execution, even through an empty assertion list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
def withBudget (sloppy : Bool) (depth rounds : Nat) : Driver Script :=
  ⟨read sloppy,fun _ => false,fun p => p.run depth rounds⟩

variable {sloppy strict : Bool} {ts : Tokens} {xs : List Assertion}
  {w t : World} {a : Assertion} {o : Observation} {os : List Observation}

theorem higher {n m r k} (depth : n ≤ m) (rounds : r ≤ k)
    (ok : Step (withBudget sloppy n r) strict w a o t) :
    Step (withBudget sloppy m k) strict w a o t := by
  obtain ⟨⟨ts,p,s,lex,parsed,run,seen,out⟩,normal,value,agrees⟩ := ok
  exact ⟨⟨ts,p,s,lex,parsed,p.grows depth rounds _ _ _ run,seen,out⟩,normal,value,agrees⟩

theorem higher_sequence {n m r k} (depth : n ≤ m) (rounds : r ≤ k)
    (trace : Sequence (withBudget sloppy n r) strict w xs os t) :
    Sequence (withBudget sloppy m k) strict w xs os t := by
  induction trace with
  | done => exact .done
  | more step _ ih => exact .more (higher depth rounds step) ih

theorem stable {source} (pass : Pass (driver sloppy) strict source) :
    ∃ ts xs os t, LexedWith lexAll strict source ts ∧ parse ts = some xs ∧
      Sequence (driver sloppy) strict {} xs os t ∧ xs ≠ [] ∧ os.length = xs.length ∧
      os.map (fun e => e.actual.datum) = xs.map (fun a => a.expected.datum) ∧
      os.map Observation.message = xs.map (fun a => a.message.success) ∧
      ∀ depth rounds, 24 ≤ depth → 8 ≤ rounds →
        execute (withBudget sloppy depth rounds) strict {} xs = some (os,t) := by
  obtain ⟨ts,xs,os,t,lex,parse,h,ne,len,values,messages⟩ := pass.observed
  exact ⟨ts,xs,os,t,lex,parse,h,ne,len,values,messages,
    fun _ _ d r => (higher_sequence (sloppy := sloppy) d r h).replay⟩

theorem admission (h : Step (driver sloppy) strict w a o t) :
    ∃ ts p s, nested a.text = some ts ∧ read sloppy strict ts = some p ∧
      hasWith ts = sloppy ∧ ¬(sloppy = true ∧ strict = true) ∧
      directive ts = false ∧ p.names.all variableName = true ∧
      p.run 24 8 ((w.publish a.sink .undef).enter strict false) = some (o.raw,s) ∧
      o.events = s.log ∧ o.raw.kind = .normal ∧ o.actual.datum = a.expected.datum := by
  obtain ⟨ts,p,s,lex,read,run,obs,_⟩ := h.computation
  obtain ⟨tag,legal,noDirective,_,names⟩ := parsed read
  exact ⟨ts,p,s,lex,read,tag,legal,noDirective,names,run,
    congrArg Observation.events obs,h.normal,h.agrees⟩

theorem no_strict_with {source} : ¬ Pass (driver true) true source := by
  rintro ⟨ts,xs,_,_,_,read,run⟩
  cases run with
  | done => exact nonempty read rfl
  | more step _ =>
    obtain ⟨_,_,_,_,_,_,bad,_⟩ := admission step
    exact bad ⟨rfl,rfl⟩

end JsProof.Test262.Completions.Flow
