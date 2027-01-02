import FlowClassRegExpContextRun
import FlowClassScriptCellWrite
import FlowLinearIsolate
import Test262RegExpLegacyMatch

/-! Reserve the optional script binding before any literals
    run. Storing a result must agree with the previous binding value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

abbrev Code := Flow.Linear.Code Frame

def heap : Cell Frame World where
  get := Frame.heap
  put f h := {f with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def zero : Frame := ⟨.undef,initial⟩

def boot : Option String → Code Unit
  | none => .done ()
  | some k => heap.embed (Flow.ScriptCell.reserve globalId (key k))

theorem boot_iff : Runs machine (boot name) zero () y ↔ start name = some y := by
  cases name with
  | none =>
    constructor <;> intro ok <;> cases ok <;> first | exact .done | rfl
  | some k =>
    rw [boot,Cell.frame]
    constructor
    · rintro ⟨w,ran,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨w,Flow.ScriptCell.reserve_iff.mp ran,rfl⟩
    intro ok
    obtain ⟨w,decl,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨w,Flow.ScriptCell.reserve_iff.mpr decl,rfl⟩

theorem began : Runs machine (boot name) zero () x ↔ Started name x := by
  refine ⟨fun run => started (boot_iff.mp run),?_⟩
  intro ok
  cases ok with
  | direct => exact .done
  | declared decl =>
    exact heap.frame.mpr ⟨_,(Flow.ScriptCell.introduced false).mpr (decl false),rfl⟩

def save (v : Objects.Value) : Option String → Code Unit
  | none => .done ()
  | some k => .read fun f =>
    (heap.embed (Flow.ScriptCell.reassign fire globalId (key k) f.prior v)).bind fun _ =>
      .read fun out => .write {out with prior := v} (.done ())

theorem save_iff :
    Runs machine (save v name) ⟨old,h⟩ () y ↔ place name old v h = some y := by
  cases name with
  | none =>
    constructor <;> intro ok <;> cases ok <;> first | exact .done | rfl
  | some k =>
    rw [save,Runs.read_iff,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,set,rest⟩
      obtain ⟨w,put,rfl⟩ := heap.frame.mp set
      rw [Runs.read_iff,Runs.write_iff] at rest
      cases rest
      exact Assign.bind_some_iff.mpr ⟨w,(Flow.ScriptCell.reassigned fires).mp put,rfl⟩
    intro ok
    obtain ⟨w,put,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨(),_,heap.frame.mpr ⟨w,(Flow.ScriptCell.reassigned fires).mpr put,rfl⟩,
      .read (.write .done)⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
