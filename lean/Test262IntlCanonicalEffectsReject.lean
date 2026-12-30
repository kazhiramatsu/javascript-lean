import Test262IntlCanonicalEffectsSyntax
import ObjectIntlLocaleCases
import ObjectIntlRows
import Test262SymbolPool

/-!
The range loop uses the invalid-tag grammar proof. In the type
loop an outer null fails at ToObject, while a primitive array
element fails only after a successful HasProperty and Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalEffects
open Values Objects


open Intl.Locales (Input text malformed Fails)
open Intl.Options (Each every each)
open Symbols (firstFree)

def Bad.input : Bad → Input
  | .nullValue => .nullValue
  | .nullItem => .element (.primitive .null)
  | .undef => .element .undef
  | .yes => .element (.primitive (.flag true))
  | .nan => .element (.primitive (.number .nan))
  | .num n => .element (.primitive (.number (.ofNat n)))
  | .symbol _ => .element (.symbol firstFree)

def Bad.value (i : Nat) : Bad → Objects.Value
  | .nullValue => .primitive .null
  | _ => .object i

def rows : Nat → List Bad → List Objects.Value
  | _,[] => []
  | i,x::xs => x.value i :: rows (i+1) xs

def Bad.checked (x : Bad) := x.input.check .type

def Certified (x : Bad) := Fails x.input .type ∧
  ∀ d, x = .symbol d → Symbols.reserve (.localId 0 (some d)) [] =
    (firstFree,[.localId 0 (some d)])

def token : Objects.Value → Bool
  | .primitive (.text tag) => malformed tag
  | _ => false

def Denied (v : Objects.Value) := ∃ tag, v = text tag ∧ Fails (.direct tag) .range

theorem invalid : ∀ v, token v = true → Denied v := by
  intro v ok
  rw [token.eq_def] at ok
  split at ok
  · exact ⟨_,rfl,.direct (Intl.Locales.invalid ok).direct⟩
  · cases ok

def Connected (ys : List Bad) (v : Objects.Value) :=
  ∃ y ∈ ys, (∃ i, v = y.value i) ∧ Certified y

theorem fromRow {i ys v} (mem : v ∈ rows i ys) :
    ∃ y ∈ ys, ∃ j, v = y.value j := by
  induction ys generalizing i with
  | nil => cases mem
  | cons y ys ih =>
    cases mem with
    | head => exact ⟨_,.head _,i,rfl⟩
    | tail _ rest =>
      obtain ⟨entry,witnessed,atId⟩ := ih rest
      exact ⟨entry,.tail _ witnessed,atId⟩

def checkErrors (xs : List Text) (ys : List Bad) :=
  every (xs.map text) token && every (rows 16 ys) (fun _ => ys.all Bad.checked) && ys.all Bad.checked

structure Errors (xs : List Text) (ys : List Bad) : Prop where
  range : Each (xs.map text) token Denied
  typeLoop : Each (rows 16 ys) (fun _ => ys.all Bad.checked) (Connected ys)
  typeInputs : ∀ y ∈ ys, Certified y

theorem errors {xs ys} (ok : checkErrors xs ys = true) : Errors xs ys := by
  rw [checkErrors,Bool.and_eq_true,Bool.and_eq_true] at ok
  have entry : ∀ y ∈ ys, Certified y := fun y mem =>
    ⟨Input.checked ((Values.checked_all _ _).mp ok.2 y mem),fun _ _ => rfl⟩
  have trace := each (P:=fun _ => ∀ y ∈ ys, Certified y) ok.1.2 (fun _ _ => entry)
  refine ⟨each ok.1.1 invalid,⟨trace.active,trace.literal,trace.trace,?_⟩,entry⟩
  intro v mem
  obtain ⟨y,source,id⟩ := fromRow mem
  exact ⟨y,source,id,entry y source⟩

end JsProof.Test262.IntlCanonicalEffects
