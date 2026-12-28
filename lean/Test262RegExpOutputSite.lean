import Test262RegExpOutputPattern

/-! RegExp.prototype.exec resolves before its argument. Omitting
the argument passes undefined, independent of preceding test calls.
The intrinsic operation performs ToString before accessing lastIndex. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (Frame native text)
open RegExpNameCreate (create Created)
open RegExpCursor (Method)
open RegExpFault (Input)
open Outcome (Follows)

def arg (s : Option Text) := (s.map text).getD .undef

def invoke (x : Frame) (h : World) (s : Option Text) :=
  if (Method.exec.lookup x.id).check h then
    RegExpNames.exec (native x) x.slots h (.object x.id) (arg s)
  else none

def Invoked (x : Frame) (h : World) (s : Option Text) out :=
  (Method.exec.lookup x.id).Read h ∧ x.slots x.id = some x.pattern ∧
  Follows (Strings.Coerced (native x).strings h (arg s) .string (native x).strings.codec.asText)
    (fun units t => RegExpNames.Executed (native x) x.pattern t x.id units) out

theorem invoke_iff : invoke x h s = some out ↔ Invoked x h s out := by
  have slot := (RegExpTemplate.original x).1
  constructor
  · unfold invoke
    split
    next called => exact fun hit =>
      ⟨RegExpMatch.Lookup.read called,slot,(RegExpNames.exec_iff slot).mp hit⟩
    next => intro no;cases no
  · rintro ⟨read,_,ok⟩
    have found : (Method.exec.lookup x.id).check h = true := by
      have seen := get_iff.mp read
      unfold RegExpMatch.Lookup.check StringMutation.read StringScripts.lookup
      rw [seen]
      exact decide_eq_true rfl
    rw [invoke,ite_eq_left found]
    exact (RegExpNames.exec_iff slot).mpr ok

def missing : Text := [117,110,100,101,102,105,110,101,100]

theorem omitted (x : Frame) (h : World) :
    RegExpNames.exec (native x) x.slots h (.object x.id) (arg none) =
      RegExpNames.run (native x) x.pattern h x.id missing := by
  rw [RegExpNames.exec,(RegExpTemplate.original x).1]
  have converted : Strings.toText (native x).strings h (arg none) = some (.normal missing,h) := rfl
  rw [converted];rfl

def result (x : Frame) (h : World) (s : Option Text) : Option (ObjectId × World) := do
  let (.normal (some i),t) ← invoke x h s | none
  return (i,t)

theorem returned (ok : result x h s = some (i,t)) :
    Invoked x h s (.normal (some i),t) := by
  obtain ⟨answer,run,last⟩ := Assign.bind_some_iff.mp ok
  split at last
  next => cases last;exact invoke_iff.mp run
  next => cases last

end JsProof.Test262.RegExpOutput
