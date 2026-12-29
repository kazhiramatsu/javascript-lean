import Test262ErrorIdentityCreate
import ObjectIteratorSetter

/-!
TC39 Error Stack Accessor Stage 3 draft, 21 May 2026. The rendering is an unconstrained string. The getter checks the receiver's own [[ErrorData]], with no prototype or trap access. The setter checks String without conversion before calling the ordinary definition of §7.3.36.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackAccess
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorIdentity (Target seed place isError Branded)
open JsProof.Objects.Iteration

abbrev V := Objects.Value
abbrev Store := ErrorIdentity.Store
abbrev Render := Store → ObjectId → Text

def key := varKey "stack"

def getStack (render : Render) (h : Store) : V → Outcome (List ObjectId) V
  | .object i =>
    if isError h (.object i) then (.normal (text (render h i)),h) else (.normal .undef,h)
  | _ => (.typeError,h)

theorem get_primitive (render : Render) (h : Store) (bad : ∀ i, v ≠ Objects.Value.object i) :
    getStack render h v = (.typeError,h) := by
  cases v with
  | object => exact False.elim (bad _ rfl)
  | _ => rfl

theorem branded (render : Render) (h : Store) (i : ObjectId) :
    (∃ s, getStack render h (.object i) = (.normal (text s),h)) ↔ Branded h (.object i) := by
  constructor
  · rintro ⟨s,eq⟩
    rw [getStack] at eq
    split at eq
    next yes => exact ErrorIdentity.isError_iff.mp yes
    next => cases eq
  · intro yes
    refine ⟨render h i,?_⟩
    rw [getStack,ite_eq_left (ErrorIdentity.isError_iff.mpr yes)]

theorem unmarked (render : Render) (h : Store) (i : ObjectId) :
    getStack render h (.object i) = (.normal .undef,h) ↔ ¬Branded h (.object i) := by
  rw [← ErrorIdentity.isError_iff,getStack]
  split
  next yes =>
    constructor
    · intro eq; cases eq
    · intro no; exact False.elim (no yes)
  next no => exact ⟨fun _ => no,fun _ => rfl⟩

def setStack (call : Calls (List ObjectId)) (h : Store) (home : ObjectId) :
    V → V → Option (Outcome (List ObjectId) V)
  | .object i,.primitive (.text s) => Setter.invoke call h home key (text s) (.object i)
  | _,_ => some (.typeError,h)

theorem set_primitive (call : Calls (List ObjectId)) (h : Store)
    (bad : ∀ i, self ≠ Objects.Value.object i) (v : V) :
    setStack call h home self v = some (.typeError,h) := by
  cases self with
  | object => exact False.elim (bad _ rfl)
  | _ => rfl

theorem no_coercion (call : Calls (List ObjectId)) (h : Store)
    (bad : ∀ s, v ≠ text s) (self : V) :
    setStack call h home self v = some (.typeError,h) := by
  cases self with
  | object =>
    cases v with
    | primitive d =>
      cases d with
      | text => exact False.elim (bad _ rfl)
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem refuses_home (call : Calls (List ObjectId)) (h : Store) (home : ObjectId) (s : Text) :
    setStack call h home (.object home) (text s) = some (.typeError,h) :=
  Setter.cannot_write_home _ _ _ _ _

theorem child {h : Store} {call : Calls (List ObjectId)} (other : home ≠ i)
    (node : h.node i = some o) :
    setStack call h home (.object i) (text s) = some out ↔
    Setter.Assigned call h i o key (text s) out := Setter.child_iff other node

theorem installed {h : Store} (other : home ≠ i) (node : h.node i = some o)
    (open_ : o.extensible = true) (miss : o.own key = none)
    (call : Calls (List ObjectId)) (s : Text) :
    setStack call h home (.object i) (text s) =
      some (.normal .undef,h.setNode i (o.put key (.fresh (text s)))) :=
  Setter.fresh_child other node open_ miss _ _

theorem locked {h : Store} (other : home ≠ i) (node : h.node i = some o)
    (closed : o.extensible = false) (miss : o.own key = none)
    (call : Calls (List ObjectId)) (s : Text) :
    setStack call h home (.object i) (text s) = some (.typeError,h) :=
  Setter.closed_child other node closed miss _ _

end JsProof.Test262.StackAccess
