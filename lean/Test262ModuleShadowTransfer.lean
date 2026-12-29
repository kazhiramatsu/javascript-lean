import Test262ModuleShadowRun

/-!
TC39 ShadowRealm proposal §§3.1.4–3.1.5, ImportValueError and ExportGetter.
An import rejection is handled in the caller realm. A missing export
instead reaches ExportGetter on the fulfillment path. Identifier
indices are local to each realm even for initially isomorphic heaps.
No particular diagnostic text is guaranteed at the boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleShadow
open Values
open ErrorFamily (Family)
open ModuleImportFailure (realm location failed)
open ModuleImportReaction (space)

inductive Side where
  | caller | guest
  deriving DecidableEq

structure ErrorAt (f : Family) (msg : Text) : Prop where
  fresh : realm.heap.node location = none
  allocated : realm.invoke f.name true (.given msg) =
    some (.object location,(realm.build f.proto (.given msg)).2)
  parent : (((realm.build f.proto (.given msg)).2.heap.node location).bind
    Objects.Object.prototype) = some f.proto

theorem error_at (f : Family) (msg : Text) : ErrorAt f msg := by
  refine ⟨rfl,ErrorFamily.direct_builtin .plain f (.given msg) true,?_⟩
  rfl

def Projection.inner : Projection → Async.Outcome
  | .numeric _ | .missing => space
  | .raised _ | .syntax => .rejected (.object location)

def Projection.outer : Projection → Async.Outcome
  | .numeric v => .fulfilled (.scalar (.number v))
  | .missing | .raised _ | .syntax => failed

def accepts (expected : Expect) (r : Projection) : Bool :=
  match r,expected with
  | .numeric v,.number n => Harness.same (.number v) (.number (.ofNat n))
  | .missing,.typeError | .raised _,.typeError | .syntax,.typeError => true
  | _,_ => false

structure CallerError (o : Async.Outcome) : Prop where
  rejected : o = failed
  prototype : ∀ msg, ErrorAt .typeError msg
  observed : ∀ msg, ModuleImportFailure.ObservedError msg
  separate : (Side.caller,location) ≠ (Side.guest,location)

theorem caller_error : CallerError failed :=
  ⟨rfl,error_at .typeError,ModuleImportFailure.observed_error,by intro h; cases h⟩

-- A numeric export is already a primitive. Checking the exported
-- binding and checking the value in the caller use the same Number.
inductive Transfer : Projection → Expect → Prop where
  | wrapped (v n) : v = Number.ofNat n →
      (Projection.numeric v).outer = .fulfilled (.scalar (.number (.ofNat n))) →
      Transfer (.numeric v) (.number n)
  | missing : Projection.missing.inner = space → CallerError Projection.missing.outer →
      Transfer .missing .typeError
  | thrown (msg) : ErrorAt .error msg →
      (Projection.raised msg).inner = .rejected (.object location) →
      CallerError (Projection.raised msg).outer → Transfer (.raised msg) .typeError
  | invalid : (∀ msg, ErrorAt .syntaxError msg) →
      Projection.syntax.inner = .rejected (.object location) →
      CallerError Projection.syntax.outer → Transfer .syntax .typeError

theorem transfer {r e} (h : accepts e r = true) : Transfer r e := by
  cases r <;> cases e <;> try contradiction
  · have same := (Harness.same_iff _ _).mp h
    cases same
    exact .wrapped _ _ rfl rfl
  · exact .missing rfl caller_error
  · exact .thrown _ (error_at _ _) rfl caller_error
  · exact .invalid (error_at _) rfl caller_error

-- Resolution of the host import and subscription of the caller may
-- each happen in either order. Observe exactly one completed check
-- and the single final report once that check returns normally.
structure Delivered (r : Projection) (e : Expect) (innerLate outerLate : Bool) : Prop where
  react : ModuleImportReaction.Waits r.inner innerLate false
  assertion : Transfer r e
  done : ModuleImportReaction.Waits r.outer outerLate true

theorem delivered {r e} (h : accepts e r = true) (a b : Bool) :
    Delivered r e a b := by
  exact ⟨ModuleImportReaction.waits (by cases r <;> rfl) a false,transfer h,
    ModuleImportReaction.waits (by cases r <;> rfl) b true⟩

end JsProof.Test262.ModuleShadow
