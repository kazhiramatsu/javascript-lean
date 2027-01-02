import FlowClassRegExpModifierCreate

/-! Independent pattern decoders share constructor lookup, allocation
    and primitive conversions. Reject malformed patterns before Set. -/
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

def decode (x : Input) : Code A :=
  (literal x.pattern).bind fun
  | .normal s => (option x.flags).bind fun
    | .normal f => .read fun _ => fetch (parseRule s f) (fun p => .done p)
    | _ => .blocked "invalid flag conversion"
  | _ => .blocked "invalid pattern conversion"

theorem decode_effect (x h) : effect (decode parseRule x) h =
    if Strings.allowed x.pattern && Strings.allowed x.code then
      (parseRule x.pattern x.code).map (fun p => (p,h)) else none := by
  rw [decode,sequence,literal_effect]
  cases Strings.allowed x.pattern
  · rfl
  rw [ite_eq_left rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,option_effect]
  cases Strings.allowed x.code
  · rfl
  change effect (fetch (parseRule x.pattern x.code) (fun p => .done p)) h = _
  cases parseRule x.pattern x.code <;> rfl

def beginSyntax (scope : Scope) (s : Source) : Code (A × ObjectId) :=
  ((constructor scope s).bind fun _ => RegExpMatch.AccessFlow.check proto).bind fun _ =>
    (allocate (raw StringFlags.prototype)).bind fun i =>
      (decode parseRule s.x).bind fun p => .done (p,i)

theorem begin_effect (scope s h) : effect (beginSyntax parseRule scope s) h =
    if canEnter h s then
      (parseRule s.x.pattern s.x.code).map (fun p => ((p,(pending h).1),(pending h).2)) else none := by
  rw [beginSyntax,((constructor_effect scope s h).conj (check_effect proto h)).thenDo,canEnter]
  cases (!s.construct || ctorName.check h) && proto.check h
  · rfl
  rw [ite_eq_left rfl,sequence]
  change effect ((decode parseRule s.x).bind fun p => .done (p,(pending h).1)) (pending h).2 = _
  rw [sequence,decode_effect]
  cases Strings.allowed s.x.pattern && Strings.allowed s.x.code <;> cases parseRule s.x.pattern s.x.code <;> rfl

end JsProof.Test262.RegExpModifier.CompileFlow
