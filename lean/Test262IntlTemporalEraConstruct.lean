import Test262IntlTemporalEraInput
import ObjectIntlDateKindRange
import ObjectIntlDateKindSlots

/-!
The calendared projection validates every literal, constructible
ISO payload and ordinary fresh receiver. Same-family pairs preserve
the first slot during construction of the second and pass the
SameTemporalType test before any locale-dependent layout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEra
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open Temporal (World Family Payload)
open TemporalConstruct (Literal Input)

open Intl.DateKind (Converted conflict supported)

theorem evaluated (m k right) : (initial m k right).evaluate = some (sample m k right) := by
  rcases m with ⟨r,p⟩
  cases k with
  | instant => cases right <;> rfl
  | plain s => cases s <;> cases r <;> cases p <;> cases right <;> kernel_rfl

theorem valid (m k right) : (initial m k right).Valid (sample m k right) :=
  TemporalConstruct.valid (evaluated ..)

abbrev Proto := Family → ObjectId

def Slot (k : Subject) (w : World Unit) (i : ObjectId) :=
  ∃ payload, w.internal i = some payload ∧ payload.family = k.family

def Made (proto : Proto) (m : Form) (k : Subject) (right : Bool) (w : World Unit)
    (i : ObjectId) (t : World Unit) :=
  w.create proto (sample m k right) = some (i,t) ∧
    w.Created proto (sample m k right) i t ∧ Slot k t i

theorem make (m : Form) (k : Subject) (right) (proto w) :
    ∃ i t, Made proto m k right w i t := by
  have ok := valid m k right
  obtain ⟨i,t,ready,fresh⟩ := World.created w proto ok.2.2.2
  exact ⟨i,t,ready,fresh,_,fresh.2.2.2.1,ok.2.2.1⟩

theorem preserved {k w i} (live : Slot k w i) (ops : Strings.Ops Unit) :
    Converted w.slots ops w.heap (.object i) (.object i) w.heap := by
  obtain ⟨v,has,kind⟩ := live
  apply Converted.slot
  unfold supported Intl.DateKind.kinds
  dsimp only [List.any,Temporal.carries,World.slots]
  rw [has]
  dsimp only
  rw [kind]
  cases k with
  | instant => rfl
  | plain s => cases s <;> rfl

theorem compatible {k w i j} (one : Slot k w i) (two : Slot k w j) :
    conflict w.slots (.object i) (.object j) = false := by
  obtain ⟨a,ea,ka⟩ := one
  obtain ⟨b,eb,kb⟩ := two
  unfold conflict Intl.DateKind.same supported Intl.DateKind.kinds
  dsimp only [List.any,List.all,Temporal.carries,World.slots]
  rw [ea,eb]
  dsimp only
  rw [ka,kb]
  cases k with
  | instant => rfl
  | plain s => cases s <;> rfl

end JsProof.Test262.IntlTemporalEra
