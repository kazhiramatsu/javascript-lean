import Test262SmGeneratedRead

/-!
Link the closed full source to the three syntax checks per input and a count of fresh errors. The ordinary and async-generator code use separate authenticated host profiles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGenerated
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def approved (helper : Profile) (p : Program) :=
  decide (helper = p.profile) && !p.inputs.isEmpty && p.inputs.all (eligible helper)

def Runs (helper : Profile) (p : Program) :=
  helper = p.profile ∧ p.inputs.isEmpty = false ∧
  ∃ t, RunsFrom helper p.inputs HarnessSelf.initial t ∧
    t.nodes.length = HarnessSelf.initial.nodes.length+p.cost ∧
    t.extra = HarnessSelf.initial.extra

theorem approved_iff : approved helper p = true ↔ Runs helper p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    runs_iff SmCaught.initial]
  constructor
  · rintro ⟨⟨aligned,nonempty⟩,t,trace⟩
    obtain ⟨size,same,_⟩ := trace.steps.state
    rw [←cost_eq] at size
    exact ⟨aligned,nonempty,t,trace,size,same⟩
  · rintro ⟨aligned,nonempty,t,trace,_⟩
    exact ⟨⟨aligned,nonempty⟩,t,trace⟩

theorem Runs.tested (ok : Runs helper p) (hit : f ∈ p.inputs) :
    f.kind = helper ∧ Invalid f.grammar f.source ∧ Invalid .script f.script ∧
    SmCaught.Rejected (rejects f) f.script := by
  obtain ⟨_,_,_,steps,_⟩ := ok
  exact steps.reached hit

def Pass (helper : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs helper p

theorem verified {helper : Profile} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmGenerated
