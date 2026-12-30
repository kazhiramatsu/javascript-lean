import Test262IntlDatePlainInput
import ObjectIntlDateKindSlots

/-!
Allocate distinct Temporal receivers and prove each conversion preserves the heap. The second constructor cannot invalidate the first slot. Both range endpoints therefore pass SameTemporalType before the projected plain-date formatting rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values Objects


open Temporal (World Payload)
abbrev Proto := Temporal.Family → ObjectId
open Intl.DateKind (Converted conflict supported)

def Has (s : CalendarShape) (w : World Unit) (i : ObjectId) (n : Int) :=
  ∃ v, w.internal i = some v ∧ v.family = s.family ∧ stamp v = some n

theorem has_value {s w i n} (ready : Has s w i n) (ops : Strings.Ops Unit) :
    Converted w.slots ops w.heap (.object i) (.object i) w.heap := by
  obtain ⟨v,live,kind,_⟩ := ready
  apply Converted.slot
  unfold supported Intl.DateKind.kinds
  dsimp only [List.any,Temporal.carries,World.slots]
  rw [live]
  dsimp only
  rw [kind]
  cases s <;> rfl

theorem noConflict {s w i j x y} (one : Has s w i x) (two : Has s w j y) :
    conflict w.slots (.object i) (.object j) = false := by
  obtain ⟨a,ea,ka,_⟩ := one
  obtain ⟨b,eb,kb,_⟩ := two
  unfold conflict Intl.DateKind.same supported Intl.DateKind.kinds
  dsimp only [List.any,List.all,Temporal.carries,World.slots]
  rw [ea,eb]
  dsimp only
  rw [ka,kb]
  cases s <;> rfl

def Created (s : CalendarShape) (proto : Proto) (n : Int) (w : World Unit)
    (i : ObjectId) (t : World Unit) :=
  Has s t i n ∧ ∃ v, w.create proto v = some (i,t) ∧ w.Created proto v i t

theorem make {s args n} (ok : Operand s args n) (proto : Proto) (w : World Unit) :
    ∃ i t, Created s proto n w i t := by
  obtain ⟨_,v,_,valid,epoch⟩ := ok.record
  obtain ⟨i,t,made,node⟩ := w.created proto valid.2.2.2
  exact ⟨i,t,⟨v,node.2.2.2.1,valid.2.2.1,epoch⟩,v,made,node⟩

def Compatible (s : CalendarShape) (proto : Proto) (x : Int) (w : World Unit)
    (i : ObjectId) : Option Int → Prop
  | none => ∀ ops, Converted w.slots ops w.heap (.object i) (.object i) w.heap
  | some y => ∃ j t, Created s proto y w j t ∧ i ≠ j ∧ Has s t i x ∧
      conflict t.slots (.object i) (.object j) = false ∧
      ∀ ops, Converted t.slots ops t.heap (.object i) (.object i) t.heap ∧
        Converted t.slots ops t.heap (.object j) (.object j) t.heap

def Ready (s : CalendarShape) (q : Schedule) :=
  ∀ proto w, ∃ i t, Created s proto q.left w i t ∧ Compatible s proto q.left t i q.right

theorem constructed {p q} (ok : Materialized p q) : Ready p.shape q := by
  intro proto w
  obtain ⟨i,t,started⟩ := make ok.1 proto w
  refine ⟨i,t,started,?_⟩
  have right := ok.2.1
  unfold Right at right
  cases ry : q.right with
  | none => exact has_value started.1
  | some y =>
    rw [ry] at right
    cases actual : p.right <;> rw [actual] at right
    · exact False.elim right
    obtain ⟨j,u,issued⟩ := make right proto t
    obtain ⟨⟨v,record,kind,ns⟩,_,_,created⟩ := started
    have live := issued.1
    obtain ⟨_,_,made⟩ := issued.2
    have node := created.2.2.1
    have old := ((made.2.2.2.2.2.2.2 i _ node).2).trans record
    have kept : Has p.shape u i q.left := ⟨v,old,kind,ns⟩
    have ne : i ≠ j := by
      intro eq;rw [eq,made.2.1] at node;cases node
    exact ⟨j,u,issued,ne,kept,noConflict kept live,fun ops =>
      ⟨has_value kept ops,has_value live ops⟩⟩

end JsProof.Test262.IntlDatePlain
