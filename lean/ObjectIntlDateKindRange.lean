import ObjectIntlDateKinds
import ObjectIntlEndpoints

/-!
Temporal §§15.6.8 and 15.7. The range methods check the receiver and both undefined operands before any conversion. Once both operands are normal, a mismatched pair fails before TimeClip or formatting, retaining all ToNumber effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateKind
abbrev Next (S A : Type) := Value → Value → Heap S → Option (Outcome S A)
variable {A S : Type}

def finish (slots : Temporal.Slots) (x y : Value) (h : Heap S) (k : Next S A) :=
  if conflict slots x y then some (.typeError,h) else k x y h

def pair (slots : Temporal.Slots) (ops : Strings.Ops S) (h : Heap S)
    (x y : Value) (k : Next S A) :=
  if Endpoints.missing x y then some (.typeError,h)
  else Outcome.after (convert slots ops h x) fun left t =>
    Outcome.after (convert slots ops t y) fun right u =>
      finish slots left right u k

def run (brand : Intl.Slots) (slots : Temporal.Slots) (ops : Strings.Ops S)
    (h : Heap S) (self x y : Value) (k : Next S A) :=
  Intl.enter brand Service.dateTime.name self [x,y] h fun _ vs t =>
    pair slots ops t (Endpoints.pair vs).1 (Endpoints.pair vs).2 k

variable {brand : Intl.Slots} {slots : Temporal.Slots} {ops : Strings.Ops S}
  {h t u : Heap S} {x y a b : Value} {i : ObjectId}

def Rejects (brand : Intl.Slots) (slots : Temporal.Slots) (ops : Strings.Ops S)
    (h : Heap S) (self x y : Value) (u : Heap S) :=
  ∀ (A : Type) (k : Next S A), run brand slots ops h self x y k = some (.typeError,u)

theorem unbranded {self : Value} (bad : initialized brand Service.dateTime.name self = false) :
    Rejects brand slots ops h self x y h := fun A _ => Intl.reject bad A _

theorem missing (ready : brand i Service.dateTime.name = true) (early : Endpoints.missing x y = true) :
    Rejects brand slots ops h (.object i) x y h := by
  intro A k
  rw [run,Intl.accepts ready]
  change pair slots ops h x y k = _
  rw [pair,early]
  rfl

theorem evaluated (ready : brand i Service.dateTime.name = true)
    (both : Endpoints.missing x y = false)
    (first : Converted slots ops h x a t) (second : Converted slots ops t y b u)
    (k : Next S A) : run brand slots ops h (.object i) x y k = finish slots a b u k := by
  rw [run,Intl.accepts ready]
  change pair slots ops h x y k = _
  rw [pair,both,ite_eq_right (by decide : false ≠ true),convert_iff.mpr first]
  change Outcome.after (convert slots ops t y) (fun r v => finish slots a r v k) = _
  rw [convert_iff.mpr second]
  rfl

theorem rejects_iff (ready : brand i Service.dateTime.name = true)
    (both : Endpoints.missing x y = false)
    (first : Converted slots ops h x a t) (second : Converted slots ops t y b u) :
    Rejects brand slots ops h (.object i) x y u ↔ conflict slots a b = true := by
  constructor
  · intro stopped
    have fail := stopped Unit (fun _ _ _ => none)
    rw [evaluated ready both first second,finish] at fail
    cases cmp : conflict slots a b with
    | true => rfl
    | false => rw [cmp] at fail;cases fail
  · intro yes A k
    rw [evaluated ready both first second,finish,yes]
    rfl

theorem firstThrows (ready : brand i Service.dateTime.name = true)
    (both : Endpoints.missing x y = false)
    (failed : convert slots ops h x = some (.throwValue e,t)) (k : Next S A) :
    run brand slots ops h (.object i) x y k = some (.throwValue e,t) := by
  rw [run,Intl.accepts ready]
  change pair slots ops h x y k = _
  rw [pair,both,ite_eq_right (by decide : false ≠ true),failed]
  rfl

theorem secondThrows (ready : brand i Service.dateTime.name = true)
    (both : Endpoints.missing x y = false) (first : Converted slots ops h x a t)
    (failed : convert slots ops t y = some (.throwValue e,u)) (k : Next S A) :
    run brand slots ops h (.object i) x y k = some (.throwValue e,u) := by
  rw [run,Intl.accepts ready]
  change pair slots ops h x y k = _
  rw [pair,both,ite_eq_right (by decide : false ≠ true),convert_iff.mpr first]
  change Outcome.after (convert slots ops t y) (fun r v => finish slots a r v k) = _
  rw [failed]
  rfl

end JsProof.Objects.Intl.DateKind
