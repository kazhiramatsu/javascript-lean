import Test262RegExpCursorRealm
import ObjectRegExpUnicode

/-! Shared literal test dispatch. Test resolves exec after conversion.
On an admitted string and the original exec method, both legacy and
Unicode routes return the non-null projection of the corresponding
intrinsic execution with exactly the same heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAttempt
open Objects
open Values (Text)
open RegExpSteps (ops)
open RegExpCursor (Context Method)
open StringScripts (World State)
open StringMatchIterator (builtinExec)
open Strings.Composition (text)
open RegExpCore (AnswerId)

def dispatch (unicode : Bool) (c : Context) :=
  if unicode then RegExpUnicode.dispatch ops c.slots builtinExec else c.library

def exec (unicode : Bool) (c : Context) (h : World) (s : Text) :=
  if unicode then RegExpUnicode.run .ecma2025 ops c.code h c.id s
  else RegExpCore.run ops c.code h c.id s

def Executed (unicode : Bool) (c : Context) (h : World) (s : Text) :=
  if unicode then RegExpUnicode.Executed .ecma2025 ops c.code h c.id s
  else RegExpCore.Executed ops c.code h c.id s

theorem exec_iff : exec u c h s = some out ↔ Executed u c h s out := by
  cases u with
  | false => exact RegExpCore.run_iff
  | true => exact RegExpUnicode.run_iff

variable {c : Context} {h : World}

theorem agrees (valid : Text.Representable s) (lookup : (Method.exec.lookup c.id).Read h) :
    RegExpUnit.test (dispatch u c) h (.object c.id) (text s) =
      Outcome.after (exec u c h s) (fun a t => some (.normal a.isSome,t)) := by
  cases u with
  | false =>
    have eq := RegExpCore.test_agrees (ops := ops) (fn := builtinExec) valid c.branded lookup
    rw [RegExpCore.exec,c.branded,Strings.Composition.as_text valid] at eq
    exact eq
  | true =>
    have eq := RegExpUnicode.test_agrees (ops := ops) (fn := builtinExec) valid c.branded lookup
    rw [RegExpUnicode.exec,c.branded,Strings.Composition.as_text valid] at eq
    exact eq

def assertTest (u : Bool) (c : Context) (h : World) (s : Text) (expected : Bool) : Option World :=
  if (Method.test.lookup c.id).check h && Strings.allowed s && (Method.exec.lookup c.id).check h then do
    let (.normal x,t) ← exec u c h s | none
    if x.isSome = expected then some t else none
  else none

structure Tested (u : Bool) (c : Context) (h : World) (s : Text) (expected : Bool) (t : World) : Prop where
  method : (Method.test.lookup c.id).Read h
  valid : Text.Representable s
  lookup : (Method.exec.lookup c.id).Read h
  called : RegExpUnit.test (dispatch u c) h (.object c.id) (text s) = some (.normal expected,t)
  intrinsic : ∃ a, Executed u c h s (.normal a,t) ∧ a.isSome = expected

theorem tested (ok : assertTest u c h s expected = some t) : Tested u c h s expected t := by
  unfold assertTest at ok
  split at ok
  next good =>
    obtain ⟨before,base⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨method,valid⟩ := Bool.and_eq_true_iff.mp before
    have key := RegExpMatch.Lookup.read base
    have size := Strings.allowed_iff.mp valid
    obtain ⟨⟨r,z⟩,actual,endTest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | typeError | throwValue => cases endTest
    | normal a =>
      change (if a.isSome = expected then some z else none) = some t at endTest
      split at endTest
      next eq =>
        cases endTest
        refine ⟨RegExpMatch.Lookup.read method,size,key,?_,a,exec_iff.mp actual,eq⟩
        rw [agrees size key,actual,← eq];rfl
      next => cases endTest
  next => cases ok

end JsProof.Test262.RegExpAttempt
