import Test262IntlConstructionCalls

/-!
The compared constructor and prototype paths are resolved on real ordinary heaps. Success requires the expected family and identity, actual construction and the appropriate observable result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)
def verifyCase (s : Service) : Action → Bool
  | .throws _ args loop => gate s args loop
  | .constructorParent =>
    read (initial s) global (key "Function") (.object functionCtor) &&
    read (initial s) functionCtor (key "prototype") (.object functionProto)
  | .back expected =>
    decide (s = expected) && read (initial s) proto (key "constructor") (.object ctor)
  | .instanceParent r expected => decide (s = expected) && fresh s r
  | .extensible r expected => expected && fresh s r

def Observed (s : Service) : Action → Prop
  | .throws _ args loop => Early s args loop
  | .constructorParent =>
    access (initial s) global (key "Function") (.object functionCtor) ∧
    access (initial s) functionCtor (key "prototype") (.object functionProto) ∧
    ∀ realm, Lineage.objectGet realm (initial s) (.object ctor) =
      some (.normal (.object functionProto),initial s)
  | .back expected =>
    s = expected ∧ access (initial s) proto (key "constructor") (.object ctor)
  | .instanceParent r expected => s = expected ∧ Constructed s r
  | .extensible r expected => expected = true ∧ Constructed s r

theorem observed {s a} (ok : verifyCase s a = true) : Observed s a := by
  cases a with
  | throws => exact early ok
  | constructorParent =>
    rw [verifyCase,Bool.and_eq_true] at ok
    exact ⟨reads ok.1,reads ok.2,constructorParent s⟩
  | back =>
    rw [verifyCase,Bool.and_eq_true] at ok
    exact ⟨of_decide_eq_true ok.1,reads ok.2⟩
  | instanceParent =>
    rw [verifyCase,Bool.and_eq_true] at ok
    exact ⟨of_decide_eq_true ok.1,constructed ok.2⟩
  | extensible =>
    rw [verifyCase,Bool.and_eq_true] at ok
    exact ⟨ok.1,constructed ok.2⟩

def verify (helper : Bool) (p : Program) : Bool :=
  decide (p.helper = helper) && bound p.service (initial p.service) &&
    verifyCase p.service p.test

def Passed (helper : Bool) (p : Program) : Prop :=
  p.helper = helper ∧ Selected p.service (initial p.service) ∧ Observed p.service p.test

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1,selected ok.1.2,observed ok.2⟩
end JsProof.Test262.IntlConstruction
