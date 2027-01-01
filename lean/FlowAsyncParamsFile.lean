import FlowAsyncParamsProgram
import FlowAsyncParamsThrow

/-! Both source adapters use the same call machine. Parser success
    validates the numeric bounds and excludes the other adapter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

variable {p : AsyncParams.Program} {strict : Bool} {raw : String}

def Success (p : AsyncParams.Program) := ∃ receipt final, Execution p receipt final

theorem success_iff (valid : p.valid = true) : Success p ↔ p.Passes := by
  constructor
  · rintro ⟨_,_,run⟩
    exact ⟨_,_,_,_,_,((execution_iff valid).mp run).1⟩
  · rintro ⟨e,l,n,s,t,run⟩
    let turns := (AsyncParams.plan n l (AsyncParams.countOK p e)).map Step.turn
    exact ⟨⟨e,l,n,s,turns⟩,{completed p e with queue := promises t},
      (execution_iff valid).mpr ⟨run,rfl,rfl⟩⟩

theorem check_iff (valid : p.valid = true) : p.check = true ↔ Success p :=
  (AsyncParams.Program.check_iff valid).trans (success_iff valid).symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncParams.lexAll strict effective ts ∧
    AsyncParams.parse ts = some p ∧ Success p

theorem pass_iff : Pass strict raw ↔ AsyncParams.Pass strict raw := by
  constructor
  · rintro ⟨ts,q,l,r,run⟩
    exact ⟨ts,q,l,r,(success_iff (AsyncParams.source r).2.2).mp run⟩
  · rintro ⟨ts,q,l,r,ok⟩
    exact ⟨ts,q,l,r,(success_iff (AsyncParams.source r).2.2).mpr ok⟩

theorem pass {src header body : String} {tokens : AsyncParams.Tokens} {p : AsyncParams.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : AsyncParams.lexAll body = .ok tokens) (parsed : AsyncParams.parse tokens = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith _ bind comment tokenized strict,parsed,
    (check_iff (AsyncParams.source parsed).2.2).mp checked⟩

theorem Pass.effects (ok : Pass strict raw) :
    ∃ ts p r t, LexedWith AsyncParams.lexAll strict raw ts ∧
      AsyncParams.parse ts = some p ∧ p.isAsync = true ∧ Execution p r t ∧
      AsyncParams.Post p r.result r.listener r.promise r.opened t.queue.machine ∧
      r.turns.filterMap report = [Async.undef] ∧ t.scope = r.result.bound.world ∧
      t.queue.pending = [] := by
  obtain ⟨ts,q,l,parsed,r,t,run⟩ := ok
  obtain ⟨_,async,valid⟩ := AsyncParams.source parsed
  exact ⟨ts,q,r,t,l,parsed,async,run,run.effects valid⟩

theorem Thrown.Pass.effects (ok : Thrown.Pass strict raw) :
    ∃ ts q e, LexedWith AsyncParamThrow.lexAll strict raw ts ∧
      AsyncParamThrow.parse ts = some q ∧ q.model.isAsync = false ∧ Thrown.Execution q e ∧
        AsyncParamThrow.Post q e := by
  obtain ⟨ts,q,e,l,parsed,run⟩ := ok
  obtain ⟨_,_,valid,sync⟩ := AsyncParamThrow.source parsed
  exact ⟨ts,q,e,l,parsed,sync,run,(Thrown.execution_iff valid).mp run⟩

end JsProof.Test262.AsyncParamsComposition
