import ObjectRegExpAbrupt
import Test262RegExpArray
import Test262StringCastInput

/-! Reuse the cast reader's function registry, object allocation and
ordered field construction. An input failure must be witnessed by the
actual ToString operation on the argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpThrow
open Objects
open RegExpCursor (Context Method)
open StringScripts (World State)
open StringCast (Registry Frame Fields load Initialized initialized)
open StringMatchIterator (builtinExec)

def ops (ms : Registry) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with strings := (StringCast.ops ms).strings}

def library (c : Context) (ms : Registry) := RegExpCore.dispatch (ops ms) c.slots builtinExec

def AtCall (c : Context) (m : Method) (x : Frame) (arg reason : Objects.Value)
    (t : World) : Prop :=
  match m with
  | .exec => RegExpCore.exec (ops x.methods) c.slots x.heap (.object c.id) arg =
      some (.throwValue reason,t)
  | .test => RegExpUnit.test (library c x.methods) x.heap (.object c.id) arg =
      some (.throwValue reason,t)

def coercion (c : Context) (ms : Registry) : Method → Strings.Ops State
  | .exec => (ops ms).strings
  | .test => (library c ms).strings

theorem input_call (bad : RegExpCore.ConversionThrow (coercion c x.methods m) x.heap arg reason t) :
    AtCall c m x arg reason t := by
  cases m with
  | exec => exact RegExpCore.subject_throw c.branded bad
  | test => exact RegExpCore.subject_test_throw bad

def failure {α : Type} : Option (Outcome State α) → Option (Objects.Value × World)
  | some (.throwValue v,h) => some (v,h)
  | _ => none

theorem failure_iff {α : Type} {result : Option (Outcome State α)} :
    failure result = some (reason,t) ↔ result = some (.throwValue reason,t) := by
  constructor
  · intro ok
    unfold failure at ok
    split at ok
    next => cases ok;rfl
    next => cases ok
  · intro eq;rw [eq];rfl

def subject (c : Context) (m : Method) (h : World) (fs : Fields) :
    Option (Objects.Value × World) := do
  if (m.lookup c.id).check h then
    let (v,x) ← load ⟨h,[]⟩ (.object fs)
    failure (Strings.toText (coercion c x.methods m) x.heap v)
  else none

def Subject (c : Context) (m : Method) (h : World) (fs : Fields)
    (reason : Objects.Value) (t : World) :=
  (m.lookup c.id).Read h ∧
  ∃ arg x, Initialized ⟨h,[]⟩ (.object fs) arg x ∧
    RegExpCore.ConversionThrow (coercion c x.methods m) x.heap arg reason t ∧
    AtCall c m x arg reason t

theorem subject_failed (ok : subject c m h fs = some (reason,t)) : Subject c m h fs reason t := by
  unfold subject at ok
  split at ok
  next lookup =>
    obtain ⟨⟨v,x⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    have bad : RegExpCore.ConversionThrow (coercion c x.methods m) x.heap v reason t :=
      Strings.coerce_iff.mp (failure_iff.mp done)
    exact ⟨RegExpMatch.Lookup.read lookup,v,x,initialized made,bad,input_call bad⟩
  next => cases ok

end JsProof.Test262.RegExpThrow
