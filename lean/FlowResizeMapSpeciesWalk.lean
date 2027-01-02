import FlowResizeMapSpeciesRead

/-! The traversal uses the resized physical source and keeps the
validated original bound. Derive the logical event list and the
concrete argument log from the same trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback.Typed (Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open TypedSpecies (resultId)
open TypedRABMapSpecies (Record)

structure Walk (r : Scenario) (e : Element) (le : Bool) (t : Block)
    (out : Trail TypedRABMapSpecies.State) : Prop where
  reads : Access r e le t
  loop : Flow.Callback.Typed.Trace body (format e).big (read r e le t)
    (TypedRABMapSpecies.machine r (format e).big) initial out
  result : out.result = .normal (.object resultId)
  log : out.heap.extra.seen.reverse = r.expected
  calls : out.events = (List.range 4).map (event r (format e).big)
  count : r.expected.length = 4
  destination : out.heap.extra.out.reverse = List.replicate 4 (TypedRABCallback.value (format e).big 0)

theorem walk_iff : Walk r e le t out ↔
    TypedRABMapSpecies.Execution r (format e).big out ∧ Access r e le t := by
  constructor
  · intro h
    have ok := supports h.reads
    exact ⟨⟨(Flow.Callback.Typed.run_iff ok (by decide : 4 ≤ Objects.Arrays.maxLength)).mp h.loop,
      (Flow.Callback.Typed.trace_iff ok).mp h.loop,h.result,h.log,h.calls,h.count,h.destination⟩,
      h.reads⟩
  · rintro ⟨h,a⟩
    exact ⟨a,(Flow.Callback.Typed.trace_iff (supports a)).mpr h.trace,h.result,
      h.log,h.calls,h.count,h.destination⟩

theorem Walk.observed (h : Walk r e le t out) :
    out.events = (List.range 4).map (Record r e le t) := by
  rw [h.calls]
  suffices ∀ xs : List Nat, xs.map (event r (format e).big) = xs.map (Record r e le t) from
    this _
  intro xs
  induction xs with
  | nil => rfl
  | cons i _ ih =>
    rw [List.map_cons,List.map_cons,ih,event,Record,access_iff.mp h.reads i]

theorem Walk.invoked (h : Walk r e le t out) (index : i ∈ List.range 4) :
    let arg := (concrete r.view e le t i).getD .undef
    let call : Objects.ArrayCallback.Invocation := ⟨.object callback,.undef,
      [arg,Objects.ArrayCallback.indexValue i,.object 0]⟩
    ∃ prior reply dst, Trace (body (format e).big call) prior reply dst := by
  have seen : Record r e le t i ∈ out.events := by
    rw [h.observed]
    suffices ∀ xs : List Nat, i ∈ xs → Record r e le t i ∈ xs.map (Record r e le t) from
      this _ index
    intro xs member
    induction member with
    | head _ => exact .head _
    | tail _ _ ih => exact .tail _ ih
  obtain ⟨prior,reply,dst,_,run⟩ :=
    Flow.Callback.Typed.Trace.called h.loop (supports h.reads) seen (by rfl)
  exact ⟨prior,reply,dst,run⟩

end JsProof.Test262.ResizeMapSpecies
