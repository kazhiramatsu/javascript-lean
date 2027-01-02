import FlowClassRegExpEscapeLoopUnit

/-! Actions share the file's lexical environment. Array and arrow objects
    allocated within an action do not escape that action's scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop.LoopFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (V fire fires allocate)
open RegExpEscape (Escaped escapeRefs Env)
open RegExpEscape.EscapeFlow (normal normal_iff)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Objects.ArrayCallback

def branch (s : Text) : Action → Code World Unit
  | .whole q => whole q s
  | .each q => byUnit q s
  | .points p => byPoint p s

theorem branch_iff {a s} : (∃ t, Runs machine (branch s a) realm () t) ↔ Action.Passed s a := by
  constructor
  · rintro ⟨_,ran⟩
    cases a with
    | whole => exact .whole (whole_iff.mp ran).1
    | each => exact .each (by_unit.mp ran).1
    | points => exact .points (by_point.mp ran).1
  intro passed
  cases passed with
  | whole valid => exact ⟨_,whole_iff.mpr ⟨valid,rfl⟩⟩
  | each valid => exact ⟨_,by_unit.mpr ⟨valid,rfl⟩⟩
  | points valid => exact ⟨_,by_point.mpr ⟨valid,rfl⟩⟩

def row : Stmt → Code RegExpEscape.Env Unit
  | .core x => RegExpEscape.EscapeFlow.row x
  | .use n a => .read fun e => fetch (RegExpEscape.lookup n e) fun s =>
    (expectTrue (Strings.allowed s)).bind fun _ =>
      (isolate realm (branch s a)).bind fun _ => .done ()

theorem row_iff {x e t} : Runs machine (row x) e () t ↔ Stepped e x t := by
  constructor
  · intro ran
    cases x with
    | core => exact .core (RegExpEscape.EscapeFlow.row_iff.mp ran)
    | use n a =>
      rw [row,Runs.read_iff] at ran
      cases seen : RegExpEscape.lookup n e with
      | none => rw [seen,fetch] at ran; cases ran
      | some s =>
        rw [seen,fetch] at ran
        obtain ⟨_,_,ok,rest⟩ := Runs.bind_iff.mp ran
        obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp ok
        obtain ⟨⟨_,_⟩,_,action,done⟩ := Runs.bind_iff.mp rest
        obtain ⟨call,rfl⟩ := Flow.Linear.isolate_iff.mp action
        cases done
        exact .use seen (Strings.allowed_iff.mp valid) (branch_iff.mp ⟨_,call⟩)
  intro given
  cases given with
  | core old => exact RegExpEscape.EscapeFlow.row_iff.mpr old
  | use seen valid passed =>
    obtain ⟨_,call⟩ := branch_iff.mpr passed
    rw [row,Runs.read_iff,seen,fetch]
    exact .bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr valid,rfl⟩)
      (.bind (Flow.Linear.isolate_iff.mpr ⟨call,rfl⟩) .done)

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
