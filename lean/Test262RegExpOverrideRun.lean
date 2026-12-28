import Test262RegExpOverridePrepare

/-! Materialize the converted flag text on the heap after
RegExpAlloc. Produce a SyntaxError witness only when that exact
text violates the flags grammar and the catch accepts the error. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOverride
open Objects
open Values (Text)
open StringScripts (World)
open RegExpCoercion (syntaxPrototype)
open Objects.RegExpOverride (Raised finish pending raised)

def convert (x : Program) (a : Invocation) :=
  let ops := operationsFor x a
  RegExpConstructor.convert ops (pending ops a.heap).2 a.value

def test (x : Program) (f : Text) (t : World) :=
  let (i,u) := finish syntaxPrototype t
  RegExpSpelling.invalid x.inner.x.pattern f && observe u i

def check (x : Program) :=
  match prepare x with
  | none => false
  | some a =>
    match convert x a with
    | some (.normal f,t) => test x f t
    | _ => false

def Verified (x : Program) :=
  ∃ a f t, Prepared x a ∧ Raised (operationsFor x a) (StringFlags.original a.realm.scope)
    syntaxPrototype x.mode a.heap a.i a.value x.inner.x.pattern f t ∧
    Caught (finish syntaxPrototype t).2 (finish syntaxPrototype t).1

theorem verified (ok : check x = true) : Verified x := by
  unfold check at ok
  split at ok
  · cases ok
  next a setup =>
    split at ok
    next f t got =>
      have ready := prepared setup
      obtain ⟨bad,hit⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨a,f,t,ready,raised ready.explicit ready.inherited ready.parent ready.sized got bad _,
        caught hit⟩
    next => cases ok

end JsProof.Test262.RegExpOverride
