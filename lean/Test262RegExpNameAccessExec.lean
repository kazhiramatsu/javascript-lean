import Test262RegExpNamePattern
import Test262RegExpNameCreate

/-! Resolve exec on the allocated receiver. Testing first reads test
and then invokes exec. For a positive test the precise array identity
and the resulting heap are available to the certificate. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameAccess
open Values (Text)
open Objects
open RegExpMatch (Lookup)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpTemplate (original Frame)
open Strings.Composition (text)
open StringScripts (World)
open StringMatchIterator (builtinExec)

def invoke (x : Frame) (h : World) (s : Text) : Option (ObjectId × World) := do
  if Strings.allowed s && (Method.exec.lookup x.id).check h then
    let (.normal (some i),t) ← RegExpNames.exec ops x.slots h (.object x.id) (text s) | none
    return (i,t)
  none

structure Matched (x : Frame) (h : World) (s : Text) (i : ObjectId) (t : World) : Prop where
  valid : s.Representable
  method : (Method.exec.lookup x.id).Read h
  result : RegExpNames.exec ops x.slots h (.object x.id) (text s) = some (.normal (some i),t)
  evidence : Outcome.Follows (Strings.Coerced ops.strings h (text s) .string ops.strings.codec.asText)
    (fun input u => RegExpNames.Executed ops x.pattern u x.id input) (.normal (some i),t)

theorem matched (ok : invoke x h s = some (i,t)) : Matched x h s i t := by
  unfold invoke at ok
  split at ok
  next good =>
    obtain ⟨size,method⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨⟨result,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError | throwValue => cases rest
    | normal ans =>
      cases ans with
      | none => cases rest
      | some =>
        cases rest
        exact ⟨Strings.allowed_iff.mp size,Lookup.read method,ran,
          (RegExpNames.exec_iff (original x).1).mp ran⟩
  next => cases ok

def methods (x : Frame) := RegExpNames.dispatch ops x.slots builtinExec

theorem Matched.test (hit : Matched x h s i t) :
    RegExpUnit.test (methods x) h (.object x.id) (text s) = some (.normal true,t) := by
  have same := RegExpNames.test_agrees (ops := ops) (fn := builtinExec)
    hit.valid (original x).1 hit.method
  rw [hit.result] at same
  exact same

end JsProof.Test262.RegExpNameAccess
