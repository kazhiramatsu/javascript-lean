import FlowResult

/-!
The source-level statement and the guarded proof rules are equivalent.
The reverse implication reconstructs the permission of every actual
request from uninstrumented execution and the call-site obligations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow

variable {m : Module} {cs : Contracts} {fn : Decl} {c : Contract}
  {s : World} {r : Val} {args : List Val} {id : Nat} {source : String}

theorem CorrectCall.guarded_wp (call : CorrectCall m cs id s r args c) :
    wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s := by
  obtain ⟨answer,last,ok,only⟩ := call.unique
  refine wp.policy_iff.mpr ⟨⟨answer,last,(only _ _).mpr ⟨rfl,rfl⟩,ok⟩,?_⟩
  intro q u visit
  change permit m cs q u
  cases q with
  | invoke i recv xs =>
    rw [permit]
    cases eq : Module.functionAt m i with
    | none => trivial
    | some fn => exact call.calls i recv xs u visit fn eq
  | enterNew i fresh nt xs =>
    rw [permit]
    cases eq : Module.functionAt m i with
    | none => trivial
    | some fn => exact call.constructions i fresh nt xs u visit fn eq
  | _ => trivial

theorem CorrectCall.iff :
    CorrectCall m cs id s r args c ↔
      wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s :=
  ⟨guarded_wp,of_wp⟩

theorem ModuleResult.satisfies (file : ModuleResult source m cs)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c) :
    Satisfies m cs fn c := by
  obtain ⟨actual,hit,named,live,correct⟩ := file.all _ _ found
  cases Option.some.inj (hit.symm.trans listed)
  refine ⟨named,live,?_⟩
  intro heap r xs pre
  let initial : World := ⟨heap,[],.undef⟩
  have proof := (wp.send_iff.mp (correct initial r xs pre).guarded_wp).2
  change wp _ (expand m (.invoke id r xs)) _ initial at proof
  rw [expand,found] at proof
  exact (wp.enter.mp proof).consequence (fun _ _ ok => ok.1)

theorem Checks.of_entries {ds : Module} {specs : Contracts}
    (named : specs.map Contract.name = ds.map Decl.name)
    (complete : ∀ i f d, Module.entryAt ds i = some f → Module.entryAt specs i = some d →
      Satisfies m cs f d) : Checks m cs ds specs := by
  induction ds generalizing specs with
  | nil => cases specs with
    | nil => exact .nil
    | cons => cases named
  | cons f rest ih =>
    cases specs with
    | nil => cases named
    | cons d tail =>
      refine .cons (complete 0 f d rfl rfl) (ih (List.cons.inj named).2 ?_)
      intro i g c found listed
      exact complete (i+1) g c found listed

theorem ModuleResult.verified (file : ModuleResult source m cs) : Verified m cs := by
  refine ⟨file.nonempty,file.names ▸ file.distinct,Checks.of_entries file.names ?_⟩
  intro i f c found listed
  exact file.satisfies (id := i+1) found listed

theorem ModuleResult.iff :
    ModuleResult source m cs ↔ parse source = .ok m ∧ Verified m cs :=
  ⟨fun file => ⟨file.binding,file.verified⟩,fun ⟨parsed,ok⟩ => ok.result parsed⟩

end JsProof.Flow
