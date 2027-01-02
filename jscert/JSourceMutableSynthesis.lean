import JSourceMutableModule

/-! Infer a live exact contract, or verify a user-selected transformation with the same proof. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {src : String} {cmds : List Param.Command}

def Param.contract (spec : Param.Form) : Contract where
  name := "run"
  pre := fun _ _ _ => True
  post := fun h _ args out t =>
    out = .ok (Param.apply spec (GuardInput.actual args)) ∧ t = h

theorem Param.live (m : Flow.Module) (spec : Param.Form) : (Param.contract spec).live m :=
  Contract.witness (args:=[]) (by simp) trivial

theorem Param.contract_iff (accepted : Param.accept src = some cmds) (spec : Param.Form) :
    ModuleResult src (Param.program cmds) [Param.contract spec] ↔ Param.form cmds = spec := by
  constructor
  · intro all
    obtain ⟨c,only,_,_,post⟩ := Param.required all
    have eq := (List.cons.inj only).1
    rw [← eq] at post
    apply Decidable.byContradiction
    intro ne
    let args := Param.probe (Param.form cmds) spec
    have e := post (Flow.Module.initial (Param.program cmds)).heap .undef args trivial
    exact Param.distinguish _ _ ne (Except.ok.inj e.1)
  · rintro rfl
    exact (Param.module_iff _ _ _).mpr
      ⟨(Param.accept_iff _ _).mp accepted,_,rfl,rfl,Param.live _ _,fun _ _ _ _ => ⟨rfl,rfl⟩⟩

def Param.infer (src : String) : Option (Flow.Module × Contracts) :=
  (Param.accept src).map fun cmds => (Param.program cmds,[Param.contract (Param.form cmds)])

theorem Param.inferred {m : Flow.Module} {cs : Contracts} (ok : Param.infer src = some (m,cs)) :
    ModuleResult src m cs := by
  unfold Param.infer at ok
  cases h : Param.accept src with
  | none => rw [h] at ok; cases ok
  | some cmds =>
    rw [h] at ok
    cases ok
    exact (Param.contract_iff h _).mpr rfl

theorem Param.exact_post :
    ModuleResult Param.example (Param.program [.reset true]) [Param.contract .clear] :=
  (Param.contract_iff Param.parsed _).mpr rfl

theorem Param.incorrect_post :
    ¬ModuleResult Param.example (Param.program [.reset true]) [Param.contract (.constant false)] :=
  fun h => by cases (Param.contract_iff Param.parsed _).mp h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.live
#print axioms JsProof.JSCert.Source.Param.contract_iff
#print axioms JsProof.JSCert.Source.Param.inferred
#print axioms JsProof.JSCert.Source.Param.exact_post
#print axioms JsProof.JSCert.Source.Param.incorrect_post
