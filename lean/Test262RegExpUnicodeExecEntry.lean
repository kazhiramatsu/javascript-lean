import Test262RegExpUnicodeExecGoals

/-! A literal carries the internal matcher of the receiver. Consult
the inherited method before converting the argument. The index policy
is explicit so an edition diagnostic can reuse the very same script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeExec
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Context Method)
open RegExpUnicode (Edition)

def call (book : Edition) (c : Context) (h : World) (s : Text) :=
  Outcome.after (Strings.toText ops.strings h (primitive s))
    fun arg t => RegExpUnicode.run book ops c.code t c.id arg

def Called (book : Edition) (c : Context) (h : World) (s : Text) :=
  Outcome.Follows (Strings.Coerced ops.strings h (primitive s) .string ops.strings.codec.asText)
    fun arg t => RegExpUnicode.Executed book ops c.code t c.id arg

theorem call_iff : call book c h s = some out ↔ Called book c h s out :=
  Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => RegExpUnicode.run_iff

theorem ordinary (c : Context) (h : World) (s : Text) :
    call .ecma2025 c h s = RegExpUnicode.exec ops c.slots h (.object c.id) (primitive s) := by
  rw [RegExpUnicode.exec,c.branded];rfl

theorem allocation (ran : Called book c h s (result,t)) : Allocated t result := by
  intro j eq
  subst result
  cases ran with
  | normal _ hit => exact RegExpUnicode.captured hit

def method (c : Context) := Method.exec.lookup c.id

def invoke (book : Edition) (c : Context) (h : World) (s : Text) :=
  if (method c).check h then call book c h s else none

def Invoked (book : Edition) (c : Context) (h : World) (s : Text)
    (out : Outcome State RegExpCore.AnswerId) :=
  (method c).Read h ∧ Called book c h s out

theorem invoked (ok : invoke book c h s = some out) : Invoked book c h s out := by
  unfold invoke at ok
  split at ok
  next yes => exact ⟨RegExpMatch.Lookup.read yes,call_iff.mp ok⟩
  next => cases ok

end JsProof.Test262.RegExpUnicodeExec
