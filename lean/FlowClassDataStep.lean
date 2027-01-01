import FlowClassDataInspect

/-! Use the descriptor VM for setup statements. Check the live callback
    flag after each command, including statements and ignored results. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
namespace JsProof.Test262.ReflectData.DataFlow
open Objects
open Objects.Reflection (Action Method)
open DescriptorScripts (State Store V)
open Descriptors.ApplyFlow (value value_effect)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Commands (receipt)

def action (strict : Bool) (support : Support) : Command → Code Unit
  | .setup s => Flow.RequestFree.embed (Descriptors.checked strict (support == .property) s)
  | .invoke use m args => (request m args).bind (consume use)
  | .own obj key e => hasOwn obj key e
  | .freeze x => freezeBinding x
  | .keys x ns => insist (decide (support = Support.compare)) (compareKeys x ns)

theorem action_matches (strict support c h) :
    effect (action strict support c) h = (perform strict support h c).map receipt := by
  cases c with
  | setup s =>
    apply Flow.Linear.to_effect
    intro t
    exact Flow.RequestFree.runs_iff.trans
      ((Descriptors.checked_iff (sys := Descriptors.isolated)).trans DescriptorScripts.step_iff.symm)
  | invoke use m args =>
    rw [action,perform]
    apply Flow.Linear.Gate.value (request_effect m args h)
    intro v t
    exact consumed ..
  | own => exact own_effect ..
  | freeze => exact freeze_effect ..
  | keys =>
    rw [action,perform]
    apply Flow.Linear.Gate.allow
    intro _
    exact keys_effect ..

def command (strict : Bool) (support : Support) (c : Command) : Code Unit :=
  (action strict support c).bind fun _ => .read fun t => insist (!t.extra.invalid) (.done ())

theorem command_effect (strict support c h) :
    effect (command strict support c) h = (step strict support h c).map receipt := by
  rw [command,sequence,action_matches,step]
  cases perform strict support h c with
  | none => rfl
  | some t =>
    change effect (.read fun (u : Store) => insist (!u.extra.invalid) (.done ())) t = _
    rw [effect]
    cases e : t.extra.invalid <;> simp only [e,Option.bind_eq_bind,Option.bind_some] <;> rfl

end JsProof.Test262.ReflectData.DataFlow
