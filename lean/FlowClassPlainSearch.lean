import FlowClassPlainFunction

/-! Run the first argument exactly once. Named and hoisted replacements
    are resolved with real property reads on the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def pattern : Query → Code V
  | .value d => .done (.primitive d)
  | .returned d => iife d

theorem pattern_iff {h q v t} : Runs machine (pattern q) h v t ↔ Queried h q v t := by
  rw [queried_iff]
  cases q with
  | value =>
    constructor
    · intro ran; cases ran; rfl
    intro eq; cases eq; exact .done
  | returned => exact iife_iff.trans immediate_iff

def named (name : String) (b : Body) : Code Offered :=
  let fn := initial.nodes.length
  (RegExpMatch.AccessFlow.check (binding name (.object fn))).bind fun _ => .read fun h =>
    (expectTrue (decide (h.node fn = some (node name fn)))).bind fun _ =>
      .done (.closure fn b)

theorem named_iff {name b h v t} :
    Runs machine (named name b) h v t ↔ Supplied h (.named name b) v t := by
  rw [named,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,look,next⟩
    obtain ⟨ok,rfl⟩ := (check_effect ..).run.mp look
    obtain ⟨_,_,node,done⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp next)
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp node
    cases done
    exact .named (checked.mp ok) (of_decide_eq_true valid)
  intro provided
  cases provided with
  | named read shape =>
    exact ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩,
      .read (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true shape,rfl⟩) .done)⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
