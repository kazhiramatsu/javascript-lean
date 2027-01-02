import JModelIntlGetterProbe
import FlowIntrinsicSnapshot
import JModelPipeline

/-!
Follow the getter through descriptor materialization, publication or
local binding, the conditional branch and its actual tests. A guarded
miss returns undefined without creating any descriptor object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.GetterMetadata
open Test262 Test262.IntlGetter Objects
open GeneratorMeta (key str V)
open Flow (Runs)
open IntrinsicOwn (HasSlot Part Fresh Reads)
open IntrinsicPlans (equal system Trace)
open IntrinsicType (Callability typeOf)
variable {S : Type} {h t u : Heap S} {global : Object} {calls : Callability}
  {gl i j g proto : ObjectId} {strict : Bool} {src : String}
  {p : IntlGetter.Program} {k : Key} {v : V}

def Installed (strict : Bool) (p : IntlGetter.Program) (global : Object)
    (calls : Callability) (h : Heap S) (gl i g proto : ObjectId) :=
  ∃ j t u, Trace (IntrinsicPlans.snapshot i proto p.attr) h j t ∧
    Bound strict global t u gl j g p.form ∧ p.form.enters (.object j) = true ∧
    Trace (callable calls j g) u () u ∧ Checked u i j g p.property p.test

theorem installed (live : Initial p global h gl i g) :
    Installed strict p global calls h gl i g proto ↔
      IntlGetter.Executed strict p global calls h gl i g proto := by
  constructor
  · rintro ⟨j,t,u,shot,bind,enters,read,tests⟩
    have run := IntrinsicPlans.trace_iff.mp shot
    obtain ⟨fresh,distinct,_⟩ := IntrinsicPlans.fresh live.holder run
    obtain ⟨get,fn⟩ := callable_iff.mp read
    exact ⟨j,t,u,IntrinsicPlans.snapshot_iff.mp run,fresh,distinct,
      (bound (fun eq => (live.declared eq).after_alloc fresh)).mp bind,
      enters,get,fn,checked.mp tests⟩
  · rintro ⟨j,t,u,shot,fresh,_,bind,enters,get,fn,tests⟩
    exact ⟨j,t,u,IntrinsicPlans.trace_iff.mpr (IntrinsicPlans.snapshot_iff.mpr shot),
      (bound (fun eq => (live.declared eq).after_alloc fresh)).mpr bind,
      enters,callable_iff.mpr ⟨get,fn⟩,checked.mpr tests⟩

def absent (i proto : ObjectId) (k : Key) : IntrinsicPlans.Code S Unit :=
  .action (fun h => do
    let (.normal .undef,t) ← IntrinsicOwn.getOwnDescriptor h i proto k | none
    pure ((),t)) "The descriptor exists."

theorem absent_iff :
    Trace (absent i proto k) h () t ↔
      IntrinsicOwn.getOwnDescriptor h i proto k = some (.normal .undef,t) := by
  rw [IntrinsicPlans.trace_iff,absent,Runs.action_iff]
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,read,done⟩ := Objects.Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      cases v with
      | primitive d => cases d <;> cases done;exact read
      | _ => cases done
    | _ => cases done
  · intro read
    exact Objects.Assign.bind_some_iff.mpr ⟨_,read,rfl⟩

def Skipped (strict : Bool) (p : IntlGetter.Program) (global : Object) (h : Heap S)
    (i proto : ObjectId) :=
  Trace (absent i proto p.attr) h () h ∧ Fixed strict global (key "propdesc") .undef ∧
    p.form.enters .undef = false

theorem skipped : Skipped strict p global h i proto ↔ Skips strict p global h i proto :=
  and_congr absent_iff (and_congr fixed Iff.rfl)

theorem no_allocation (ok : Skipped strict p global h i proto) :
    ¬ Trace (IntrinsicPlans.snapshot i proto p.attr) h j t := by
  intro shot
  have someObj := IntrinsicPlans.snapshot_iff.mp (IntrinsicPlans.trace_iff.mp shot)
  cases (absent_iff.mp ok.1).symm.trans someObj

structure Evidence (strict : Bool) (p : IntlGetter.Program) : Prop where
  registered : p.property ∈ IntlAPI.getters p.family
  guarded : p.property = "caseFirst" → p.form.guarded = true
  expected : p.test.Correct p.property
  present : ∀ (S : Type) global calls (h : Heap S) gl i g proto,
    Initial p global h gl i g → calls g = true → Installed strict p global calls h gl i g proto
  missing : ∀ (S : Type) global (h : Heap S) i proto o, p.form.guarded = true →
    h.node i = some o → o.own p.attr = none → Skipped strict p global h i proto

theorem evidence : Evidence strict p ↔ IntlGetter.Verified strict p :=
  ⟨fun ok => ⟨ok.registered,ok.guarded,ok.expected,
    fun S a b h g i j k live yes => (installed live).mp (ok.present S a b h g i j k live yes),
    fun S a h i j o yes node miss => skipped.mp (ok.missing S a h i j o yes node miss)⟩,
   fun ok => ⟨ok.registered,ok.guarded,ok.expected,
    fun S a b h g i j k live yes => (installed live).mpr (ok.installed S a b h g i j k live yes),
    fun S a h i j o yes node miss => skipped.mpr (ok.absent S a h i j o yes node miss)⟩⟩

theorem example_run (ok : Evidence strict p) :
    Installed strict p (initialGlobal p) (fun i => i == 2) (IntlGetter.realm p) 0 1 2 3 :=
  ok.present _ _ _ _ _ _ _ _ (initial p) rfl

theorem optional (ok : Evidence strict p) (guarded : p.form.guarded = true) :
    Skipped strict p {} (Heap.mk [{},{}] ()) 0 1 :=
  ok.missing _ _ _ _ _ {} guarded rfl rfl

theorem file {W Q R : Type} (machine : Flow.System W Q R) (s : W) :
    IntlGetter.Pass strict src ↔
    Accepted machine s IntlGetter.lexAll IntlGetter.parse strict src (Evidence strict) := by
  rw [accepted_iff,IntlGetter.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl evidence.symm)

end JsProof.JSCert.Registered.GetterMetadata
