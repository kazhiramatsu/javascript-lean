import FlowTypedRABSequenceView
import FlowTypedArrayVisits

/-! Run the original command order once per constructor visit, including
duplicates. The final logical buffer and the byte-level evidence agree
at both ends and at every intermediate boundary. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSequence
open Flow.Linear (Code machine effect ask require isolate)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorStable (Engine Action Mutation Rule setCell Steps)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {A D : Type} {e : Element} {le : Bool} {s t : Buffer} {b d : Block}
  {i n x : Nat} {rule : Rule} {m : Mutation} {eng : Engine A}
  {q : A} {xs ys : List (Action A)}

open Objects.DataViews (zeros)
open IteratorStable (empty empty_image)
open TypedArrayFamily (Visits visits_iff)
variable {l : Lens eng} {p : IteratorStable.Module D A}

def execute (l : Lens eng) (e : Element) (xs : List (Action A)) :=
  Flow.Series.compile (step l e) xs

theorem trace (ok : Route l e le s b xs t d) : Trace (execute l e xs) s () t :=
  Flow.Linear.Paired.trace ok

theorem unique {other : Buffer} {final : Block} {le' : Bool}
    (first : Route l e le s b xs t d) (second : Route l e le' s b xs other final) : t = other := by
  have a := Flow.Linear.trace_iff.mp (trace first)
  have b := Flow.Linear.trace_iff.mp (trace second)
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2

def sample (l : Lens eng) (p : IteratorStable.Module D A) (e : Element) : Code Unit Unit :=
  (isolate (empty p.setup.initial) (execute l e p.actions)).bind fun _ => .done ()

def Performed (l : Lens eng) (p : IteratorStable.Module D A) (le : Bool) (e : Element) :=
  ∃ t d, Route l e le (empty p.setup.initial) (extent e p.setup.initial zeros) p.actions t d

theorem performed_iff (room : p.setup.initial ≤ 8) :
    Performed l p le e ↔ IteratorStable.Performs p eng le e := by
  have image := empty_image e le room
  constructor
  · rintro ⟨t,d,ok⟩
    exact ⟨t,d,(route_iff image).mp ok,snapshot_iff.mp (Flow.Linear.Paired.finish ok)⟩
  · rintro ⟨t,d,ran,_⟩
    exact ⟨t,d,(route_iff image).mpr ran⟩

theorem sampled (ran : Performed l p le e) : Trace (sample l p e) () () () := by
  obtain ⟨_,_,ok⟩ := ran
  rw [sample,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  exact ⟨_,_,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (trace ok),rfl⟩,.done⟩

def Batch (l : Lens eng) (p : IteratorStable.Module D A) (le : Bool) (kinds : List Element) :=
  Trace (TypedArrayVisits.visit (sample l p) kinds) () kinds () ∧ Visits (Performed l p le) kinds

theorem batch_iff {kinds : List Element} (room : p.setup.initial ≤ 8) :
    Batch l p le kinds ↔ Visits (IteratorStable.Performs p eng le) kinds := by
  rw [Batch,TypedArrayVisits.visit_iff,visits_iff,visits_iff]
  constructor
  · intro ok e mem; exact (performed_iff room).mp (ok.2 e mem)
  · intro ok
    have every : ∀ e ∈ kinds, Performed l p le e := fun e mem =>
      (performed_iff room).mpr (ok e mem)
    exact ⟨⟨rfl,fun e mem => sampled (every e mem)⟩,every⟩

def Executed (l : Lens eng) (p : IteratorStable.Module D A) :=
  p.setup.Ready ∧ ∀ le enabled, Batch l p le (ForOf.Resize.constructors enabled)

theorem executed_iff :
    Executed l p ↔ IteratorStable.Executed p eng :=
  ⟨fun ⟨ready,loop⟩ => ⟨ready,fun le enabled => (batch_iff ready.size).mp (loop le enabled)⟩,
    fun ran => ⟨ran.setup,fun le enabled => (batch_iff ran.setup.size).mpr (ran.loop le enabled)⟩⟩

end JsProof.Test262.ResizeSequence
