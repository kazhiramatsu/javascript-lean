import FlowTypedOrdinarySteps
import FlowIndependent
import FlowTypedCallbackInit
import Test262TypedArrayOrdinaryRun

/-! A key-list callback always starts from the post-setup heap. Check
the detach bit and both externally shared prototypes in every report.
A missing key list indicates one call with the default argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayOrdinaryComposition
open TypedArrayOrdinary
open Flow.Linear (Code machine effect sequence fetch continue_eq lookup_eq)
open Objects (Key ObjectId)
open Values (Text)

def Execution (h : Store) (ops : List Action) (off : Bool) (keys : Option (List Text)) :=
  (∀ ks, keys = some ks → ks.length ≤ Objects.ArraySearch.limit) ∧
  Flow.Independent.Trace Flow.Linear.expansion h
    (fun arg => Flow.Series.compile (command arg) ops)
    (fun _ _ t => t.extra.detached = off ∧ t.node 1 = h.node 1 ∧ t.node 2 = h.node 2)
    (keys.getD [[]])

variable {h : Store} {ops : List Action} {off : Bool} {keys : Option (List Text)}
  {p : TypedArrayOrdinary.Program}

theorem execution_iff :
    Execution h ops off keys ↔ TypedArrayOrdinary.Execution h ops off keys := by
  rw [Execution,Flow.Independent.trace_iff]
  constructor
  · rintro ⟨bound,each⟩
    have one : ∀ arg ∈ keys.getD [[]], TypedArrayOrdinary.Callback h ops off arg := by
      intro arg seen
      obtain ⟨⟨⟩,t,ran,post⟩ := each arg seen
      exact callback_iff.mp ⟨t,ran,post⟩
    cases keys with
    | none => exact .single (one [] (.head _))
    | some ks => exact .multiple (bound ks rfl) one (executed ks (bound ks rfl) one)
  · intro ran
    have all : (∀ ks, keys = some ks → ks.length ≤ Objects.ArraySearch.limit) ∧
        ∀ arg ∈ keys.getD [[]], TypedArrayOrdinary.Callback h ops off arg := by
      cases ran with
      | single cb =>
        refine ⟨fun _ no => (by cases no),fun arg seen => ?_⟩
        have eq : arg = [] := List.mem_singleton.mp seen
        exact eq.symm ▸ cb
      | multiple bound each _ => exact ⟨fun _ eq => Option.some.inj eq ▸ bound,each⟩
    refine ⟨all.1,fun arg seen => ?_⟩
    obtain ⟨t,trace,post⟩ := callback_iff.mpr (all.2 arg seen)
    exact ⟨(),t,trace,post⟩

def Visit (p : TypedArrayOrdinary.Program) (h : Store) (le : Bool)
    (f : TypedArrayFamily.Factory) (k : Objects.TypedArrays.Element) :=
  ∃ mem, TypedFill.Initialized p.sample k (p.effective f) le mem ∧ Execution h p.actions p.detach p.keys

structure Verified (p : TypedArrayOrdinary.Program) : Prop where
  contents : p.sample.check = true
  invokes : ∃ h, Trace [] start p.setup h ∧ Execution h p.actions p.detach p.keys ∧
    ∀ flags half little, ∀ f ∈ p.options flags,
      TypedArrayFamily.Visits (Visit p h little f) (p.sample.family.elements half)

theorem verified_iff : Verified p ↔ TypedArrayOrdinary.Verified p := by
  constructor
  · rintro ⟨valid,h,init,run,all⟩
    obtain ⟨legal,setup⟩ := trace_iff.mp init
    refine ⟨valid,legal,h,setup,execution_iff.mp run,?_⟩
    intro flags half little factory chosen
    apply TypedArrayFamily.visits_iff.mpr
    intro k hit
    obtain ⟨mem,ready,visits⟩ :=
      TypedArrayFamily.visits_iff.mp (all flags half little factory chosen) k hit
    exact ⟨mem,TypedFill.initialized_iff.mp ready,execution_iff.mp visits⟩
  · rintro ⟨valid,legal,h,setup,calls⟩
    refine ⟨valid,h,trace_iff.mpr ⟨legal,setup⟩,execution_iff.mpr calls.executed,?_⟩
    intro flags half little factory chosen
    apply TypedArrayFamily.visits_iff.mpr
    intro k hit
    obtain ⟨mem,ready,visits⟩ :=
      TypedArrayFamily.visits_iff.mp (calls.runs flags half little factory chosen) k hit
    exact ⟨mem,TypedFill.initialized_iff.mpr ready,execution_iff.mpr visits⟩

end JsProof.Test262.TypedArrayOrdinaryComposition
