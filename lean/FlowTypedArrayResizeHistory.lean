import FlowTypedArrayResizeMethod

/-!
The first two method calls must return normally after their resize
catch. The third is checked against the exception selected by the
last resize, with a sentinel throw after any normal return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


theorem next {X : Type} {knt : Event → Code State X} {out : X}
    (ok : item.valid = true) :
    Trace ((step fb s k le item resources).bind knt) a out t ↔
      ∃ ev, Occurs s k a.extent item resources ev ∧
        Trace (knt ev) (advance s k le a ev) out t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨ev,mid,head,tail⟩
    obtain ⟨occurred,rfl⟩ := (step_iff ok).mp (Flow.VM.execution_iff.mpr head)
    exact ⟨ev,occurred,Flow.VM.execution_iff.mpr tail⟩
  · rintro ⟨ev,occurred,tail⟩
    exact ⟨ev,_,Flow.VM.execution_iff.mp ((step_iff ok).mpr ⟨occurred,rfl⟩),
      Flow.VM.execution_iff.mp tail⟩

theorem continue_if {X : Type} {cond : Prop} [Decidable cond] {x : Code State X} {out : X} :
    Trace (Flow.Linear.require cond x) a out t ↔ cond ∧ Trace x a out t := by
  rw [Trace,Flow.VM.execution_iff,require_iff,Trace,Flow.VM.execution_iff]

def phases (fb : Calls Unit) (p : TypedArrayResize.Program) (k : Element)
    (le : Bool) (r : Schedule) : Code State History :=
  (step fb p.setup k le p.first r.first).bind fun first =>
  Flow.Linear.require (first.outcome.normalExit = true) <|
  (step fb p.setup k le p.second r.second).bind fun second =>
  Flow.Linear.require (second.outcome.normalExit = true) <|
  (step fb p.setup k le p.last r.last).bind fun last =>
    Flow.Linear.require (chosen p last = caught last) (.done ⟨first,second,last⟩)

def start (s : Setup) (k : Element) (bytes : Bytes) : State :=
  ⟨s.extent k,bytes⟩

def finish (s : Setup) (k : Element) (le : Bool) (h : History) (bytes : Bytes) : State :=
  ⟨h.last.extent,h.heap s k le bytes⟩

theorem phases_iff (ok : p.valid = true) {initial : Bytes} :
    Trace (phases fb p k le r) (start p.setup k initial) h t ↔
      Executes p k r h ∧ t = finish p.setup k le h initial := by
  obtain ⟨_,first,second,last⟩ := valid_iff.mp ok
  rw [phases,next first]
  constructor
  · rintro ⟨one,a,more⟩
    obtain ⟨normal,more⟩ := continue_if.mp more
    obtain ⟨two,b,more⟩ := (next second).mp more
    obtain ⟨again,more⟩ := continue_if.mp more
    obtain ⟨three,c,more⟩ := (next last).mp more
    obtain ⟨matched,done⟩ := continue_if.mp more
    cases Flow.VM.execution_iff.mp done
    exact ⟨⟨a,normal,b,again,c,matched⟩,rfl⟩
  · rintro ⟨exec,rfl⟩
    exact ⟨h.first,exec.first,continue_if.mpr ⟨exec.next,(next second).mpr
      ⟨h.second,exec.second,continue_if.mpr ⟨exec.again,(next last).mpr
        ⟨h.last,exec.last,continue_if.mpr ⟨exec.expected,Flow.VM.execution_iff.mpr
          (by cases h;exact .done)⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TypedArrayResizeComposition
