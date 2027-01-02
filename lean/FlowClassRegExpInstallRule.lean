import FlowClassRegExpReadRule

/-! The payload type is independent of the original flags. Publish
    only the newly allocated object's flag list and perform Set(0)
    on the pending object before exposing its identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.CompileFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch Cell)
open StringScripts (World)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (assign check_effect)
open RegExpInvalid.ErrorFlow (literal option literal_effect option_effect)
open RegExpFault (Input)
open RegExpConstructor (raw zero)
open StringFlags (Realm Scope create)
open RegExpContext.ContextFlow (heapCell Plan remember)
open ModifierFlow (constructor constructor_effect pending scopeAfter write_effect)
variable {A : Type} (parseRule : Values.Text → Values.Text → Option A)

def installAt (flags : Values.Text) (p : A) (i : ObjectId) : Plan (A × ObjectId) :=
  (remember i flags).bind fun _ =>
    (heapCell.embed (assign i RegExpExec.lastKey zero)).bind fun _ => .done (p,i)

theorem finish_effect (flags) (p : A) (r : Realm) :
    effect (installAt flags p (pending r.heap).1) ⟨(pending r.heap).2,r.scope⟩ =
      some ((p,(create r flags).1),(create r flags).2) := by
  rw [installAt,sequence]
  change effect ((heapCell.embed (assign (pending r.heap).1 RegExpExec.lastKey zero)).bind
      fun _ => .done (p,(pending r.heap).1))
    ⟨(pending r.heap).2,scopeAfter r.scope (pending r.heap).1 flags⟩ = _
  rw [sequence,Cell.embedded,heapCell,write_effect]
  rfl

def instantiate (s : Source) : Plan (A × ObjectId) :=
  .read fun r => (heapCell.embed (beginSyntax parseRule r.scope s)).bind fun a =>
    installAt s.x.code a.1 a.2

theorem instantiate_effect (s r) :
    effect (instantiate parseRule s) r =
      if canEnter r.heap s then (parseRule s.x.pattern s.x.code).map fun p =>
        ((p,(create r s.x.code).1),(create r s.x.code).2)
      else none := by
  rw [instantiate,effect,sequence,Cell.embedded]
  change ((effect (beginSyntax parseRule r.scope s) r.heap).map
    (fun a => (a.1,heapCell.put r a.2)) >>= _) = _
  rw [begin_effect]
  cases canEnter r.heap s
  · rfl
  cases parseRule s.x.pattern s.x.code with
  | none => rfl
  | some p => exact finish_effect _ p r

end JsProof.Test262.RegExpModifier.CompileFlow
