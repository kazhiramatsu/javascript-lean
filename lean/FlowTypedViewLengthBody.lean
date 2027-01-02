import FlowTypedViewLengthSafety
import Test262TypedViewLength

/-! Enter each callback with a freshly opened view, the initial local
unset, and precisely the decisions supplied by the caller. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open TypedResizeComposition (openView open_iff)
open TypedArrayFactoryComposition (required followed)

def setup (p : TypedViewLength.Program) (e : Element) :=
  let b := p.fresh e
  let l := p.layout e
  require (b.size ≤ b.maximum ∧ b.maximum ≤ 512)
    (assertResult (openView targetId l.view b) (l.record (.live b.size)))

theorem setup_iff : Trace (setup p e) () () () ↔ Allocated p e := by
  rw [setup,required,assert_iff,open_iff]
  exact ⟨fun ⟨cap,ok⟩ => ⟨(TypedArrayResize.widths e).1,cap,ok⟩,
    fun ok => ⟨ok.capacity,ok.constructed⟩⟩

def execute (p : TypedViewLength.Program) (call : Objects.Calls Unit)
    (bits : List Bool) (e : Element) : Code Unit Unit :=
  (setup p e).bind fun _ =>
    (isolate (p.fresh e,none,bits)
      (Flow.Series.compile (step (p.layout e) true call) p.instructions)).bind fun r =>
        require (r.2.2.2 = []) (.done ())

theorem executed : Trace (execute p call bits e) () () () ↔
    Allocated p e ∧ ∃ t v, Run (p.layout e) true call p.instructions
      (p.fresh e,none,bits) (t,v,[]) := by
  rw [execute,followed,setup_iff]
  apply and_congr Iff.rfl
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,t,v,rest⟩,⟨⟩,program,post⟩
    have stop : rest = [] := (require_iff.mp post).1
    subst rest
    exact ⟨t,v,Flow.VM.execution_iff.mpr (isolate_iff.mp program).1⟩
  · rintro ⟨t,v,run⟩
    exact ⟨((),t,v,[]),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩

def RunsAll (p : TypedViewLength.Program) (e : Element) :=
  ∀ (call : Objects.Calls Unit) (schedule : List Bool),
    schedule.length = attempts p.instructions → Trace (execute p call schedule e) () () ()

theorem all_iff : RunsAll p e ↔ All p e := by
  constructor
  · intro ok
    let absent : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
    have spec := ok absent
    exact ⟨(executed.mp (spec _ (List.length_replicate (a:=true)))).1,
      (total_iff (call:=absent)).mp fun bits len => (executed.mp (spec bits len)).2⟩
  · intro old call bits len
    exact executed.mpr ⟨old.initial,all_runs old.coverage call bits len⟩

end JsProof.Test262.TypedViewLengthComposition
