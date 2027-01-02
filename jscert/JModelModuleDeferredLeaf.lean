import JModelModuleDeferredThen
import JModelModuleGoalRead
import FlowDynamicActiveScript

/-!
The Script uses the deferred-import grammar. A separate JavaScript
dependency must consume the whole empty source and link. Derive all
possible resolver responses from this source and the issued request,
without assuming a body execution or a particular host namespace id.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeferredLeaf
open Test262 Test262.DynamicDeferred
open DynamicActiveComposition (Trace literal literal_iff)
open Flow (System Runs)

variable {W Q R S : Type} {sys : System W Q R} {s : W}
  {strict : Bool} {root dep : Modules.File} {p : DynamicDeferred.Program}
  {files : List Modules.File}

theorem source_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) (DynamicLiteral.parse .deferred)
      root.source) s p s ↔ DynamicLiteral.Reads .deferred strict root.source p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply DynamicLiteral.decoded strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · rintro ⟨_,ts,_,lex,read⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨ts,lex,read⟩

def Client (sys : System W Q R) (s : W) (strict : Bool)
    (root dep : Modules.File) (p : DynamicDeferred.Program) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) (DynamicLiteral.parse .deferred)
    root.source) s p s ∧ DynamicActive.Enters strict p.form ∧
    Trace strict (literal p strict) (p.snapshot strict) ∧
    Modules.Parse.ascii p.specifier = some dep.name ∧
    DynamicSource.JavaScript root.name dep.name dep ∧
    Modules.table [dep] = some (table dep) ∧ Modules.Links (table dep) dep.name .ready ∧
    ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected

theorem target (h : Client sys s strict root dep p) :
    DynamicDeferred.Target root dep p :=
  ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

theorem delivers (h : Client sys s strict root dep p)
    (machine : ModuleDeferredComposition.System S) (body : ModuleDeferred.Body S)
    (state : ModuleDeferred.Cell S) (id : Nat) :
    DeferredThen.Delivery machine body state id dep (p.snapshot strict).batch (resolved id) state ∧
      (resolved id).lookup 0 = some (.settled (.fulfilled (.object id))) ∧
      (resolved id).queue = [] ∧ (resolved id).unhandled = [] :=
  ⟨DeferredThen.delivery_iff.mpr (DynamicDeferred.delivers (target h) strict body state id),
    rfl,rfl,rfl⟩

theorem client_iff : Client sys s strict root dep p ↔ Obtained strict root dep p := by
  constructor
  · intro h
    refine ⟨source_iff.mp h.1,h.2.1,literal_iff.mp h.2.2.1,rfl,target h,rfl,rfl,
      h.2.2.2.2.2.2.2,rfl,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
    intro σ body state id
    exact DeferredThen.delivery_iff.mp
      (delivers h (ModuleDeferredComposition.guarded body) body state id).1
  · intro h
    exact ⟨source_iff.mpr h.parsed,h.reached,literal_iff.mpr h.ran,
      h.loaded.name,h.loaded.file,h.loaded.supplied,h.loaded.linked,h.assertions⟩

def GraphObservation (sys : System W Q R) (s : W) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root dep p, files = [root,dep] ∧ Client sys s strict root dep p

theorem file (sys : System W Q R) (s : W) :
    DynamicDeferred.Pass strict files ↔ GraphObservation sys s strict files := by
  unfold GraphObservation
  constructor
  · rintro ⟨root,dep,p,rfl,h⟩; exact ⟨root,dep,p,rfl,client_iff.mpr h⟩
  · rintro ⟨root,dep,p,rfl,h⟩; exact ⟨root,dep,p,rfl,client_iff.mp h⟩

end JsProof.JSCert.Registered.DeferredLeaf
