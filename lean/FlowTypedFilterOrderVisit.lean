import FlowTypedFilterOrderSequence

/-! The object receiving the getter and the observations of the
post-scan heap all come from the parsed program. Earlier counter
values are still excluded at the comparison boundary. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrderComposition
open TypedFilterOrder
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff)
open DataViewFlow (Trace)
open TypedCallbackCount (source)
variable {p : TypedFilterOrder.Program} {k : Element} {f : Factory} {le symbol : Bool}
  {mem : Objects.DataViews.Bytes} {fam : Family} {w : Witness} {i n : Nat}
open TypedAnswerComposition (Opened opened_iff)
open TypedCallbackCountComposition (cell)
open TypedFill (Initialized initialized_iff)
open Flow.Callback.Typed (trace_iff)
open TypedSpeciesComposition (edit_iff)

def Installed (symbol : Bool) :=
  Trace (TypedSpeciesComposition.edit box) TypedSpecies.initial () boxed ∧
  Trace (TypedSpeciesComposition.edit (edit symbol)) boxed () (placed symbol)

theorem installed_iff : Installed symbol ↔
    TypedSpecies.Changed TypedSpecies.initial box boxed ∧
    TypedSpecies.Changed boxed (edit symbol) (placed symbol) := by
  rw [Installed,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,edit_iff,edit_iff]

def Executed (p : TypedFilterOrder.Program) (k : Element) (f : Factory) (le : Bool) :=
  let s := source p.family p.n
  let last := finishAt p.family p.n 0 p.n
  Installed p.symbol ∧
  Opened opening (s.request.layout k f) (s.request.capacity k) ∧
  (∃ mem, Initialized s k f le mem ∧ (s.record k f).length = some p.n ∧
    Joint p.family p.n p.symbol (cell p.family p.n k f le mem) (original (s.record k f)) ∧
    ∀ event ∈ last.events, event.index < p.n ∧ event = (job p.family p.n).event event.index ∧
      event.slot = .normal (some ((s.snapshot k f le mem).value event.index))) ∧
  last.heap.extra.calls = p.n ∧ last.heap.extra.writes = 0 ∧ last.events.length = p.n ∧
  p.last = p.expected ∧ (returned p.symbol p.last p.n).extra.before = p.answer ∧
  (∀ i, i < p.n → (returned p.symbol i p.n).extra.before = false)

theorem executed_iff : Executed p k f le ↔ Completed p k f le := by
  constructor
  · rintro ⟨installed,opened,⟨mem,ready,len,joint,seen⟩,count,writes,events,expected,equal,prior⟩
    obtain ⟨box,placed⟩ := installed_iff.mp installed
    obtain ⟨walk,measure⟩ := joint_iff.mp joint
    exact ⟨box,placed,
      ⟨opened_iff.mp opened,(trace_iff (supports ready)).mp walk,count,writes,events,
        mem,initialized_iff.mp ready,len,seen⟩,metered_iff.mp measure,expected,equal,prior⟩
  · intro old
    obtain ⟨opens,walk,count,writes,events,mem,ready,len,seen⟩ := old.collectedAll
    have bytes := initialized_iff.mpr ready
    exact ⟨installed_iff.mpr ⟨old.assigned,old.installed⟩,opened_iff.mpr opens,
      ⟨mem,bytes,len,joint_iff.mpr ⟨(trace_iff (supports bytes)).mpr walk,
        metered_iff.mpr old.allocated⟩,seen⟩,count,writes,events,old.count,old.before,old.earlier⟩

end JsProof.Test262.TypedFilterOrderComposition
