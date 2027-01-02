import FlowDataViewPrimitiveObserve
import FlowDataViewBytesScript

/-!
Each trial uses a fresh conversion heap. The write history remains
unchanged, as does the view slot at any split between trials.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewPrimitiveComposition
open Objects Objects.DataViews DataViewPrimitive Flow.Linear
open DataViewBytes (World Event)
open DataViewFlow (Trace)
variable {p : DataViewPrimitive.Program} {w u : World} {id : ObjectId} {t : Test}
  {r : Reply} {e : Event} {ts : List Test} {events : List Event} {evidence : Evidence}
  {slot : Slot} {strict : Bool}


theorem trial_eq (hit : SlotAt w id slot) (t : Test) :
    effect (trial id t) w = (perform w id t).map (fun result => (result,w)) := by
  rw [trial,effect,sequence,isolate_eq,getter_eq hit,perform]
  cases convert t.hooks with
  | none => rfl
  | some reply =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    cases toOffset reply.1 with
    | none => rfl
    | some index =>
      dsimp only [Option.map,Bind.bind,Option.bind,Pure.pure]
      rw [sequence,result_eq,preserved hit]
      cases observe w (request w id t index reply.2).1 with
      | none => rfl
      | some ev =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [sequence,verdict_eq]
        cases accepts reply.2 t.expected ev.reply <;> rfl

theorem trial_iff (hit : SlotAt w id slot) :
    Trace (trial id t) w (r,e) u ↔ Performed w id t r e ∧ w = u := by
  rw [Trace,trace_iff,trial_eq hit,← perform_iff]
  cases perform w id t with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | some pair => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

def trials (id : ObjectId) := Flow.Events.compile (trial id)

theorem trials_iff (hit : SlotAt w id slot) :
    Trace (trials id ts) w evidence u ↔ Executes w id ts evidence ∧ w = u := by
  induction ts generalizing evidence with
  | nil =>
    constructor
    · intro h; cases trace_iff.mp h; exact ⟨.nil,rfl⟩
    · rintro ⟨run,rfl⟩;cases run;exact .refl
  | cons t ts ih =>
    rw [Trace,Flow.VM.execution_iff,trials,Flow.Events.cons]
    constructor
    · rintro ⟨⟨r,e⟩,mid,tail,first,last,rfl⟩
      obtain ⟨one,rfl⟩ := (trial_iff hit).mp (Flow.VM.execution_iff.mpr first)
      obtain ⟨rest,eq⟩ := ih.mp (Flow.VM.execution_iff.mpr last)
      exact ⟨.cons one rest,eq⟩
    · rintro ⟨run,rfl⟩
      cases run with
      | cons first last =>
        exact ⟨_,_,_,Flow.VM.execution_iff.mp ((trial_iff hit).mpr ⟨first,rfl⟩),
          Flow.VM.execution_iff.mp (ih.mpr ⟨last,rfl⟩),rfl⟩

theorem append {left right : List Test} (hit : SlotAt w id slot) :
    Trace (trials id (left ++ right)) w evidence w ↔
      ∃ pre post, Trace (trials id left) w pre w ∧ Trace (trials id right) w post w ∧
        evidence = pre ++ post := by
  rw [Trace,Flow.VM.execution_iff,trials,Flow.Events.append]
  constructor
  · rintro ⟨pre,mid,post,a,b,same⟩
    cases ((trials_iff hit).mp (Flow.VM.execution_iff.mpr a)).2
    exact ⟨pre,post,Flow.VM.execution_iff.mpr a,Flow.VM.execution_iff.mpr b,same⟩
  · rintro ⟨pre,post,a,b,same⟩
    exact ⟨pre,_,post,Flow.VM.execution_iff.mp a,Flow.VM.execution_iff.mp b,same⟩

end JsProof.Test262.DataViewPrimitiveComposition
