import FlowTypedOrdinarySteps
import FlowIndependent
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

def Verified (p : TypedArrayOrdinary.Program) :=
  p.sample.check = true ∧ ∃ h, Trace [] start p.setup h ∧ Execution h p.actions p.detach p.keys

theorem verified_iff : Verified p ↔ TypedArrayOrdinary.Verified p := by
  constructor
  · rintro ⟨valid,h,init,run⟩
    obtain ⟨legal,setup⟩ := trace_iff.mp init
    have executed := execution_iff.mp run
    refine ⟨valid,legal,h,setup,executed,?_⟩
    intro flags half little factory chosen
    apply TypedArrayFamily.visits_iff.mpr
    intro k hit
    obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared valid hit (selected chosen) little
    exact ⟨mem,ready,executed⟩
  · rintro ⟨valid,legal,h,setup,calls⟩
    exact ⟨valid,h,trace_iff.mpr ⟨legal,setup⟩,execution_iff.mpr calls.executed⟩

end JsProof.Test262.TypedArrayOrdinaryComposition
