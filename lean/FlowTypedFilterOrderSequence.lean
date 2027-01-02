import FlowTypedFilterOrderMeter
import FlowLinearPair

/-! Run the callback loop on the actual source bytes. Only after it
returns does the meter receive the counter read from the final heap.
Species resolution consumes precisely that installed meter. -/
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
open Flow.Callback
open Flow.Linear.Pair (Combined expand left right left_then right_then)
open Objects.TypedArrays.Callback.Count (Job Counter)
open TypedCallbackCountComposition (increment cell)
open TypedCallbackCount (physical)
open TypedFill (Initialized initialized_iff)
open Flow (Runs)

theorem supports (ok : Initialized (source fam n) k f le mem) :
    Typed.Supports increment (job fam n) (cell fam n k f le mem) (loop fam n) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro h j active
  change j < n at active
  change some (((source fam n).snapshot k f le mem).value j) =
    (if j < n then some (job fam n).cell else none)
  rw [physical (initialized_iff.mp ok) active,ite_eq_left active]; rfl

abbrev Task := Combined (Objects.Heap Meter) (Profile.State Counter)
  (Job × Profile.Call) Flow.Reply
abbrev engine := Flow.plain (expand (S:=Objects.Heap Meter) (Entry.machine increment).expand)

def sequence (fam : Family) (n : Nat) (symbol : Bool) (read : Typed.Read Counter) (w : Witness) :
    Task (Objects.Completion Objects.Value × Objects.Completion Witness) :=
  let q := loop fam n
  (right (Typed.walk (job fam n) read q q.loop.begin 0 q.length)).bind fun result =>
    .read fun current => .write (entered symbol current.2.heap.extra.calls,current.2) <|
      (left (Flow.TypedSpecies.produce (allocate n w.view.element) (fire n) builder w (.size 0))).bind fun dst =>
        .done (result,dst)

def Joint (fam : Family) (n : Nat) (symbol : Bool) (read : Typed.Read Counter) (w : Witness) :=
  let last := finishAt fam n 0 n
  Flow.VM.Trace engine.expand
    (Flow.VM.start (sequence fam n symbol read w) (entered symbol 0,⟨(job fam n).state 0,[]⟩))
    (Flow.VM.start (.done (last.result,.normal (fresh w.view.element 0)))
      (returned symbol last.heap.extra.calls n,⟨last.heap,last.events.reverse⟩))

theorem joint_iff {read : Typed.Read Counter} :
    Joint fam n symbol read w ↔
      Typed.Trace increment (job fam n) read (loop fam n) ((job fam n).state 0) (finishAt fam n 0 n) ∧
      Metered symbol (finishAt fam n 0 n).heap.extra.calls n w := by
  rw [Joint,Flow.VM.execution_iff,Typed.Trace,Flow.VM.execution_iff,sequence]
  dsimp only
  change Runs engine _ _ _ _ ↔ _
  rw [right_then]
  constructor
  · rintro ⟨result,now,run,more⟩
    obtain ⟨dst,post,fire,done⟩ := left_then.mp (Runs.write_iff.mp (Runs.read_iff.mp more))
    obtain ⟨answer,state⟩ := Runs.done_iff.mp done
    cases answer; cases state
    exact ⟨run,Flow.Linear.trace_iff.mpr fire⟩
  · rintro ⟨scan,result⟩
    exact ⟨_,_,scan,.read (.write (left_then.mpr ⟨_,_,Flow.Linear.trace_iff.mp result,.done⟩))⟩

end JsProof.Test262.TypedFilterOrderComposition
