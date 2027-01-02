import FlowClassRegExpAliasArgument

/-! First load the method, then evaluate the pattern, call the recompile
    algorithm, and return the original receiver identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

def invokePlan (name : String) (a : Input) (f : Option Text) : Plan ObjectId :=
  (follow name).bind fun i => (RegExpRecompile.ChangeFlow.read (method i)).bind fun _ =>
    (parameterPlan name i a).bind fun value =>
      (RegExpRecompile.ChangeFlow.apply i value (optional f) .normal).bind fun _ => .done i

theorem invoke_iff {name a f i} :
    Runs machine (invokePlan name a f) m i t ↔ invoke m name a f = some (i,t) := by
  rw [invokePlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,body⟩
    obtain ⟨bound,eq⟩ := follow_iff.mp first
    subst u
    obtain ⟨_,w,lookup,rest⟩ := Runs.bind_iff.mp body
    obtain ⟨seen,eq⟩ := read_iff.mp lookup
    subst w
    obtain ⟨_,_,param,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,op,last⟩ := Runs.bind_iff.mp more
    cases last
    rw [invoke,reference_iff.mpr bound]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left (checked.mpr seen),parameter_iff.mp param]
    dsimp only [Option.bind_some]
    rw [call_iff.mp op]
    rfl
  intro result
  have seen := invoked result
  rw [invoke,reference_iff.mpr seen.bound] at result
  dsimp only [Option.bind_eq_bind,Option.bind_some] at result
  rw [ite_eq_left (checked.mpr seen.lookup)] at result
  obtain ⟨⟨_,_⟩,arg,tail⟩ := Assign.bind_some_iff.mp result
  obtain ⟨_,op,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨_,_,follow_iff.mpr ⟨seen.bound,rfl⟩,.bind (read_iff.mpr ⟨seen.lookup,rfl⟩)
    (.bind (parameter_iff.mpr arg) (.bind (call_iff.mpr op) .done))⟩

theorem invoke_again (eq : Same m n) {name a f i} (seen : Invoked m name a f i t) :
    ∃ u, Runs machine (invokePlan name a f) n i u ∧ Same t u := by
  obtain ⟨bound,lookup,v,u,first,last⟩ := seen
  rw [eq.heap] at lookup
  obtain ⟨_,param,kept⟩ := parameter_again eq first
  obtain ⟨_,call,after⟩ := kept.compiled respects last
  exact ⟨_,.bind (read_again eq bound) (.bind (read_iff.mpr ⟨lookup,rfl⟩)
    (.bind param (.bind (apply_iff.mpr call) .done))),after⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
