import FlowClassRegExpModifierScope

/-! A constructor first resolves its target and checks the argument
    brand. Both receiver forms allocate a pending receiver before
    converting either string or compiling it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

open RegExpInvalid.ErrorFlow (literal option literal_effect option_effect)
open StringScripts.StringFlow (allocate)

def constructor (scope : Scope) (s : Source) : Code Unit :=
  if s.construct then
    (RegExpMatch.AccessFlow.check ctorName).bind fun _ =>
      (Flow.ObjectEffect.lift fun h => StringFlags.isRegExp scope h s.x.value).bind fun
      | .normal false => .done ()
      | _ => .blocked "expected primitive input"
  else .done ()

theorem constructor_effect (scope s h) :
    Confirms h (constructor scope s) (!s.construct || ctorName.check h) := by
  rw [Confirms,constructor]
  cases s.construct
  · rfl
  rw [ite_eq_left rfl,(check_effect ..).thenDo]
  rfl

def decode (x : Input) : Code Literal :=
  (literal x.pattern).bind fun
  | .normal s => (option x.flags).bind fun
    | .normal f => .read fun _ => fetch (compile ⟨s,some f⟩) (fun p => .done p)
    | _ => .blocked "invalid flag conversion"
  | _ => .blocked "invalid pattern conversion"

theorem decode_effect (x h) : effect (decode x) h =
    if Strings.allowed x.pattern && Strings.allowed x.code then
      (compile x).map (fun p => (p,h)) else none := by
  rw [decode,sequence,literal_effect]
  cases Strings.allowed x.pattern
  · rfl
  rw [ite_eq_left rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,option_effect]
  cases Strings.allowed x.code
  · rfl
  change effect (fetch (compile x) (fun p => .done p)) h = _
  cases compile x <;> rfl

def pending (h : World) := h.allocate (raw StringFlags.prototype)

def beginLiteral (scope : Scope) (s : Source) : Code (Literal × ObjectId) :=
  ((constructor scope s).bind fun _ => RegExpMatch.AccessFlow.check proto).bind fun _ =>
    (allocate (raw StringFlags.prototype)).bind fun i =>
      (decode s.x).bind fun p => .done (p,i)

theorem begin_effect (scope s h) : effect (beginLiteral scope s) h =
    if canEnter h s then
      (compile s.x).map (fun p => ((p,(pending h).1),(pending h).2)) else none := by
  rw [beginLiteral,((constructor_effect scope s h).conj (check_effect proto h)).thenDo,canEnter]
  cases (!s.construct || ctorName.check h) && proto.check h
  · rfl
  rw [ite_eq_left rfl,sequence]
  change effect ((decode s.x).bind fun p => .done (p,(pending h).1)) (pending h).2 = _
  rw [sequence,decode_effect]
  cases Strings.allowed s.x.pattern && Strings.allowed s.x.code <;> cases compile s.x <;> rfl

end JsProof.Test262.RegExpModifier.ModifierFlow
