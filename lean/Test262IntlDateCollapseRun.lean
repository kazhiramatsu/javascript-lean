import Test262IntlDateCollapseUTC
import Test262IntlDateCollapseRealm
import ObjectIntlDateCollapseResult

/-!
Per-choice format, range and parts outcomes. The first block has no gap assumption. In the second block a distinct millisecond pair requires the explicit pattern table condition. The host's Gregorian UTC premise concerns Date construction and decomposition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCollapse
open Values Objects


open Intl.DateCollapse (atSecond Data allowed Shared Compared)
open Intl.DateConflict (Field)
open Intl.Constraint (Column)
open Intl.Options (ascii)

def Choice.Typed (c : Choice) :=
  (∃ fs : List (Field × String), fs ≠ [] ∧
    fs.map (fun (k,v) => (k.name,v)) = c.fields ∧
    fs.all (fun (k,v) => !k.rule.reject (ascii v)) = true) ∨
  (c.fields = [(Column.dateStyle.name,"long"),(Column.timeStyle.name,"short")] ∧
    Column.dateStyle.rule.Valid (ascii "long") ∧ Column.timeStyle.rule.Valid (ascii "short"))

theorem typed (c : Choice) : c.Typed := by
  cases c with
  | date => exact .inl ⟨[(.year,"numeric"),(.month,"short"),(.day,"numeric")],List.cons_ne_nil _ _,rfl,rfl⟩
  | time => exact .inl ⟨[(.minute,"numeric"),(.second,"numeric")],List.cons_ne_nil _ _,rfl,rfl⟩
  | both => exact .inl ⟨[(.month,"short"),(.day,"numeric"),(.minute,"numeric")],List.cons_ne_nil _ _,rfl,rfl⟩
  | style => exact .inr ⟨rfl,⟨"long",.tail _ (.head _),rfl⟩,
      ⟨"short",.tail _ (.tail _ (.tail _ (.head _))),rfl⟩⟩

def Match (d : Data) (parts : Bool) (a b : Dates.Parts) (x y : Int) : Prop :=
  let xs := Intl.DateCollapse.range d a b x y
  xs = (d.single x).map Intl.DateCollapse.shared ∧ Shared xs ∧ Compared parts xs (d.single x)

structure FirstBlock (p : Program) (v : Int) : Prop where
  allocation : Made p.repeated v
  ordinary : Single (first p.parts v) 16 v
  interval : Range p.parts (first p.parts v) 16 16 v v
  all : ∀ (data : Choice → Data) c, Match (data c) p.parts p.repeated p.repeated v v

structure PairBlock (p : Program) (x y : Int) : Prop where
  leftDate : Made p.left x
  rightDate : Made p.right y
  sameSecond : atSecond p.left = atSecond p.right
  separate : (16 : Nat) ≠ 17
  ordinary : Single (both p.parts x y) 16 x
  interval : Range p.parts (both p.parts x y) 16 17 x y
  all : ∀ (data : Choice → Data) c, allowed (data c) p.left p.right →
    Match (data c) p.parts p.left p.right x y

structure Passed (p : Program) : Prop where
  choices : ∀ c, Choice.Typed c
  formatter : ∀ s proto, IntlDateZoned.Dispatched s proto
  same : ∃ v, FirstBlock p v
  pair : ∃ x y, PairBlock p x y

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,same⟩ := ok
  obtain ⟨v,firstOK⟩ := found a
  obtain ⟨x,left⟩ := found b
  obtain ⟨y,right⟩ := found c
  have one := singleton p.parts v
  have two := measured p.parts x y
  have sameLocal := whole_sound same
  refine ⟨typed,IntlDateZoned.dispatched,
    ⟨v,firstOK,single firstOK.valid one,range p.parts firstOK.valid firstOK.valid one one,?_⟩,
    ⟨x,y,left,right,sameLocal,by decide,single left.valid two.first,
      range p.parts left.valid right.valid two.first two.second,?_⟩⟩
  · intro d choice
    exact Intl.DateCollapse.collapsed (d choice) rfl (fun diff => False.elim (diff rfl)) _ _ _
  · intro d choice guardGap
    exact Intl.DateCollapse.collapsed (d choice) sameLocal guardGap _ _ _

end JsProof.Test262.IntlDateCollapse
