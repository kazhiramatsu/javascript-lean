import ObjectIntlGetterArray
import Test262IntlOptionsSyntax
import Test262IntlConstructionRealm

/-!
Source-level checks for a direct assert.throws / defineProperty call
and a sequence of computed getters. A missing required type cannot be
masked by a later exception. A normal or unsupported get never proves
that it threw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptions
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open Objects.Intl.Options (Getter Asserted assert_getter frame realm valid keys)
open IntlConstruction (Selected selected bound initial)

def checkForm (s : Service) (omitLocale : Bool) : Form → Bool
  | .defined seed name =>
    let x : Getter := ⟨.string name,false,seed⟩
    valid s omitLocale && x.newEntry && x.reached s (keys s)
  | .computed ns => !omitLocale && !ns.isEmpty && decide (ns.length ≤ Arrays.maxLength) &&
      ns.all (Intl.Options.Loop.test s)

def Checked (s : Service) (omitLocale : Bool) : Form → Prop
  | .defined seed name =>
    Asserted s omitLocale ⟨.string name,false,seed⟩ (⟨realm ++ [],()⟩ : Store)
  | .computed ns => omitLocale = false ∧ ns.isEmpty = false ∧
      ∀ sym, Intl.Options.Loop.Iterated sym s ns

theorem checked {s b f} (ok : checkForm s b f = true) : Checked s b f := by
  cases f with
  | defined seed name =>
    rw [checkForm,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact assert_getter (frame _ _) ok.1.1 ok.1.2 ok.2
  | computed ns =>
    rw [checkForm,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',Bool.not_eq_true'] at ok
    exact ⟨ok.1.1.1,ok.1.1.2,fun sym =>
      Intl.Options.Loop.iterated sym (of_decide_eq_true ok.1.2) ok.2⟩

def verify (path : Route) (p : Program) : Bool :=
  decide (route p.service = path) && bound p.service (initial p.service) &&
    checkForm p.service p.omitted p.shape

structure Passed (path : Route) (p : Program) : Prop where
  routed : route p.service = path
  boundService : Selected p.service (initial p.service)
  asserts : Checked p.service p.omitted p.shape

theorem verified {path p} (ok : verify path p = true) : Passed path p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1,selected ok.1.2,checked ok.2⟩
end JsProof.Test262.IntlOptions
