import JModelModuleUpdateOpen

/-!
The provider installs the closure against the writable, still undefined
slot. Evaluating the variable initializer then changes that same slot.
The default export is resolved separately as the callable handle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateProvider
open Test262 Test262.DynamicUpdate
open UpdateOpen
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {p : Provider} {s : First} {fn : Installed}

def Attached (p : Provider) (fn : Installed) :=
  ModuleGlobal.acquire ModuleGlobal.standard .functionCall = some .globalObject ∧
    ModuleGlobal.fresh p.property = true ∧ p.field ≠ p.parameter ∧
    fn = ⟨p.property,⟨p.address,p.parameter⟩⟩

theorem attached_iff : Attached p fn ↔
    install ModuleGlobal.standard p.name p.property p.field p.parameter = some fn := by
  refine ⟨?_,captured⟩
  rintro ⟨obj,fresh,ne,rfl⟩
  rw [install,obj]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fresh,decide_eq_true ne]
  rfl

def Launched (p : Provider) (s : First) :=
  ∃ e, Open p.code e ∧ ModuleLive.slot p.address e = some (.direct true (some ModuleLive.undef)) ∧
    ModuleLive.lookup p.db p.name p.field = some (.found p.address) ∧
    Attached p s.fn ∧
    Runs machine (ModuleLiveComposition.command p.db p.name (assignment p)) e () s.locals ∧
    Member p.db p.name "default" s.locals p.handle

theorem launched_iff : Launched p s ↔ beginProvider p = some s := by
  unfold beginProvider
  constructor
  · rintro ⟨e,opened,slot,found,fn,initialized,held⟩
    refine bind_some_iff.mpr ⟨_,open_iff.mp opened,?_⟩
    refine bind_some_iff.mpr ⟨(),by rw [decide_eq_true slot];rfl,?_⟩
    refine bind_some_iff.mpr ⟨(),by rw [decide_eq_true found];rfl,?_⟩
    refine bind_some_iff.mpr ⟨_,attached_iff.mp fn,?_⟩
    refine bind_some_iff.mpr ⟨_,ModuleLiveComposition.command_iff.mp initialized,?_⟩
    exact bind_some_iff.mpr ⟨(),by rw [decide_eq_true (member_iff.mp held)];rfl,rfl⟩
  · intro h
    obtain ⟨e,read,h⟩ := bind_some_iff.mp h
    obtain ⟨_,slot,h⟩ := bind_some_iff.mp h
    obtain ⟨_,found,h⟩ := bind_some_iff.mp h
    obtain ⟨_,fn,h⟩ := bind_some_iff.mp h
    obtain ⟨_,init,h⟩ := bind_some_iff.mp h
    obtain ⟨_,held,h⟩ := bind_some_iff.mp h
    cases h
    exact ⟨e,open_iff.mpr read,of_decide_eq_true (DynamicArgument.guard_ok slot),
      of_decide_eq_true (DynamicArgument.guard_ok found),attached_iff.mpr fn,
      ModuleLiveComposition.command_iff.mpr init,
      member_iff.mpr (of_decide_eq_true (DynamicArgument.guard_ok held))⟩

theorem access (h : Launched p s) :
    s.fn.fn.target = p.address ∧ s.fn.name = p.property ∧
    Member p.db p.name p.field s.locals (.scalar p.initial) := by
  have live := begun (launched_iff.mp h)
  exact ⟨live.target,live.receiver,member_iff.mpr live.access⟩

end JsProof.JSCert.Registered.UpdateProvider
