import Test262IntlTemporalEraConstruct

/-!
A range check is valid in the final heap. Preserve both internal
slots and show that the ordinary range dispatcher reaches the supplied
format continuation with the exact same two identities.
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

open Intl.DateKind (Converted)

def Enter (w : World Unit) (i j : ObjectId) :=
  ∀ (brand : Intl.Slots) owner, brand owner Intl.Service.dateTime.name = true →
    ∀ ops (A : Type) (next : Intl.DateKind.Next Unit A),
    Intl.DateKind.run brand w.slots ops w.heap (.object owner) (.object i) (.object j) next =
      next (.object i) (.object j) w.heap

theorem enter {w i j k} (a : Slot k w i) (b : Slot k w j) : Enter w i j := by
  intro brand owner service ops A next
  rw [Intl.DateKind.evaluated service (x:=.object i) (y:=.object j) rfl
    (preserved a ops) (preserved b ops),Intl.DateKind.finish,compatible a b]
  rfl

def Pair (proto : Proto) (m : Form) (k : Subject) (w : World Unit) (i : ObjectId) :=
  ∃ j u, Made proto m k true w j u ∧ i ≠ j ∧ u.internal i = some (sample m k false) ∧
    Enter u i j

def Initial (m : Form) (k : Subject) :=
  ∀ proto w, ∃ i t, Made proto m k false w i t ∧
    (∀ ops, Converted t.slots ops t.heap (.object i) (.object i) t.heap) ∧
    (m.range = true → Pair proto m k t i)

theorem allocated (m k) : Initial m k := by
  intro proto w
  obtain ⟨i,t,one⟩ := make m k false proto w
  refine ⟨i,t,one,preserved one.2.2,?_⟩
  intro _
  obtain ⟨j,u,two⟩ := make m k true proto t
  have a := one.2.1
  have b := two.2.1
  have node := a.2.2.1
  have old := ((b.2.2.2.2.2.2.2 i _ node).2).trans a.2.2.2.1
  have live : Slot k u i := ⟨_,old,(valid m k false).2.2.1⟩
  have distinct : i ≠ j := by
    intro eq
    rw [eq,b.2.1] at node
    cases node
  exact ⟨j,u,two,distinct,old,enter live two.2.2⟩

structure Provided (m : Form) (k : Subject) : Prop where
  exactArgs : ∀ right t, t ∈ args m k right → t.Exact
  validated : ∀ right, (initial m k right).Valid (sample m k right)
  calendarSlot : ∀ right, wellFormed m k right = true
  dispatch : Initial m k
  layout : solve k = some (resolved k)
  hasEra : (resolved k).fields.contains .era = k.keep

theorem provided (m k) : Provided m k :=
  ⟨exactArgs m k,valid m k,explicit m k,allocated m k,defaults k,included k⟩

end JsProof.Test262.IntlTemporalEra
