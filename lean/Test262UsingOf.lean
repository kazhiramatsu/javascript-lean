import Test262UsingOfRead

/-!
This is the draft explicit resource management grammar and is
registered separately from all edition 16 readers. Resource declarations
without a call produce no promise jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UsingOf
open AsyncFromSync (lexAll)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p out, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Run strict p out

def bothModes (p : Program) := check false p && check true p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : bothModes p = true) (strict : Bool) : Pass strict (script strict raw) := by
  rw [bothModes,Bool.and_eq_true] at ok
  have yes : check strict p = true := by cases strict; exact ok.1; exact ok.2
  obtain ⟨out,run⟩ := check_iff.mp yes
  exact ⟨ts,p,out,lexedWith lexAll bind comment tokens strict,parsed,run⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts p out, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      action strict p = some out ∧ out.value.kind = .normal ∧
      (∀ b, p = .dormant b → out.code = some b ∧
        out.value.asValue = (prior strict).getD .undef ∧
        out.state = ({} : Completions.State).declare "f" .asyncFunction ∧
        out.comparisons = []) ∧
      (∀ b, p = .nulls b → out.state.env = [] ∧ out.value = ⟨.normal,prior strict⟩) ∧
      (p = .immediateBreak → out.state.env = [] ∧ out.value = Completions.undefined) ∧
      (∀ q, p = .assign q → ∃ t, out.assigned = some t ∧
        out.comparisons = [(GeneratorMeta.num 1,GeneratorMeta.num 1),(t.observed,t.observed)] ∧
        t.target = GeneratorMeta.num q.expected) := by
  obtain ⟨ts,p,out,lexed,parsed,run⟩ := ok
  refine ⟨ts,p,out,lexed,parsed,run.1,run.2,?_,?_,?_,?_⟩
  · rintro b rfl
    obtain ⟨v,inv,closure,value,state,_,empty⟩ := untouched strict b
    have eq := Option.some.inj (run.1.symm.trans inv.1)
    exact eq.symm ▸ And.intro closure ⟨value,state,empty⟩
  · rintro b rfl
    obtain ⟨env,c,_⟩ := null_completion run
    exact ⟨env,c⟩
  · rintro rfl
    obtain ⟨env,c,_⟩ := break_completion run
    exact ⟨env,c⟩
  · rintro q rfl
    obtain ⟨t,hit,recorded,_,eq,_⟩ := result run
    exact ⟨t,hit,recorded,eq⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ check strict p = true := by
  obtain ⟨ts,p,out,lexed,parsed,run⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr ⟨out,run⟩⟩

end JsProof.Test262.UsingOf
