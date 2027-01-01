import FlowClassFactoryBrand

/-! Resolve the expected constructor before evaluating the thunk. An
    exception commits the effects of receiver and argument evaluation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {s t : World} {actual : Domain} {q : Fresh.Call} {e : Factory.Expected}

def deny (e : Factory.Expected) (q : Fresh.Call) : Task Domain :=
  (resolve e).bind fun expected =>
  (sub (FreshFlow.select q)).bind fun d => checkBrand d q.post expected

theorem deny_iff :
    Runs machine (deny e q) s actual t ↔ Denied s e q actual t := by
  rw [deny,Runs.bind_iff]
  constructor
  · rintro ⟨expected,_,test,rest⟩
    obtain ⟨known,rfl⟩ := resolve_iff.mp test
    obtain ⟨d,_,picked,last⟩ := sub_bind.mp rest
    obtain ⟨selects,rfl⟩ := FreshFlow.select_iff.mp picked
    obtain ⟨⟨a,r,tag,prep,own,missing,origin⟩,rfl,rfl⟩ := (checkBrand_iff (s := s)).mp last
    exact ⟨known,FreshFlow.invocation_iff.mp (FreshFlow.selected_error selects tag prep missing),
      d,a,r,selects,tag,prep,own,missing,origin,rfl⟩
  · rintro ⟨known,_,d,a,r,selects,tag,prep,own,missing,origin,rfl⟩
    exact ⟨actual,s,resolve_iff.mpr ⟨known,rfl⟩,sub_bind.mpr
      ⟨d,d.state,FreshFlow.select_iff.mpr ⟨selects,rfl⟩,
        (checkBrand_iff (s := s)).mpr ⟨⟨a,r,tag,prep,own,missing,origin⟩,rfl,rfl⟩⟩⟩

theorem callee (run : Runs machine (deny e q) s actual t) :
    ∃ d, Runs FreshFlow.machine (FreshFlow.select q) s.state d t.state ∧
      lookup d.closure.ctx.owner s.origins = some actual ∧
      Runs FreshFlow.machine (FreshFlow.invokeFrom d q.post) t.state .typeError t.state := by
  obtain ⟨_,_,d,_,_,selected,tag,prep,_,missing,origin,rfl⟩ := deny_iff.mp run
  exact ⟨d,FreshFlow.select_iff.mpr ⟨selected,rfl⟩,origin,FreshFlow.missing_brand tag prep missing _⟩

end JsProof.Test262.Classes.FactoryFlow
