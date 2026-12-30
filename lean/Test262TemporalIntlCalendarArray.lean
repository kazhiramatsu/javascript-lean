import Test262TemporalIntlCalendarInput

/-!
Nested arrays are materialized from the evaluated elements.
Fresh array identities are private until each literal has finished.
Use the same outer array on both iterations, including the final length
read. The binding pair is initialized from the current inner array.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

structure ListIds where
  outer : ObjectId
  firstRow : ObjectId
  secondRow : ObjectId
  format : ObjectId
  locale : ObjectId

def ListIds.entries (d : ListIds) : List V := [.object d.firstRow,.object d.secondRow]

structure Saved (a : Intrinsics) (w : World S) (d : ListIds) : Prop where
  first : ServiceObject a .formatter w d.format
  second : ServiceObject a .locale w d.locale
  firstFields : Available w d.firstRow 2 0 (components .formatter d.format)
  secondFields : Available w d.secondRow 2 0 (components .locale d.locale)
  loop : Available w d.outer 2 0 d.entries

structure Prepared (strict : Bool) (r : Realm) (a : Intrinsics)
    (w t : World S) (d : ListIds) : Prop where
  arrays : ∃ u v, Row r a .formatter w d.format d.firstRow u ∧
    Row r a .locale u d.locale d.secondRow v ∧ TemporalTypes.Literal r v d.entries d.outer t
  identity : d.format ≠ d.locale
  bound : TemporalBuiltin.Bound strict "intlCalendarObjects" d.outer
  saved : Saved a t d

def lengthTwo : V := .primitive (.number (.ofNat 2))

def lengthRead (w : World S) (i : ObjectId) := Reads w.heap i lengthKey lengthTwo

def bindingName (op : Method) := if op = .replace then "calendarLike" else "calendar"

structure Destructured (strict : Bool) (op : Method) (w : World S)
    (outer pos row : Nat) (f : Service) (i : ObjectId) : Prop where
  length : lengthRead w outer
  next : Reads w.heap outer (indexKey pos) (.object row)
  first : lengthRead w row ∧ Reads w.heap row (indexKey 0) f.label
  name : Bound strict "name" f.label
  second : lengthRead w row ∧ Reads w.heap row (indexKey 1) (.object i)
  calendar : Bound strict (bindingName op) (.object i)

variable {S : Type} {w t : World S} {d : ListIds} {r : Realm} {s : Site} {a : Intrinsics}

theorem Saved.later (x : Saved a w d) (e : w.extendsHeap t) : Saved a t d :=
  ⟨x.first.later e,x.second.later e,x.firstFields.later e,x.secondFields.later e,x.loop.later e⟩

theorem prepare (strict : Bool) (h : Live r a s w) :
    ∃ t d, Prepared strict r a w t d ∧ w.extendsHeap t := by
  obtain ⟨i,j,u,x,wu⟩ := row h .formatter
  obtain ⟨k,m,v,y,uv⟩ := row (h.later wu) .locale
  let parts : List V := [.object j,.object m]
  obtain ⟨l,t,array,seen,vt⟩ := TemporalTypes.literal (vs := parts) r v
    (show 2 ≤ Arrays.maxLength by decide)
  have ut := World.append uv vt
  have diff : i ≠ k := by
    obtain ⟨_,act,_⟩ := y.elements
    intro eq
    have hit := x.object.node
    rw [eq,act.fresh] at hit
    cases hit
  exact ⟨t,⟨l,j,m,i,k⟩,⟨⟨u,v,x,y,array⟩,diff,TemporalBuiltin.bound _ _ _,
    x.object.later ut,y.object.later vt,x.access.later ut,y.access.later vt,seen⟩,World.append wu ut⟩

theorem destructure (strict : Bool) (op : Method) (ready : Saved a w d) :
    Destructured strict op w d.outer 0 d.firstRow .formatter d.format ∧
    Destructured strict op w d.outer 1 d.secondRow .locale d.locale ∧ lengthRead w d.outer := by
  obtain ⟨size,get⟩ := ready.loop.2 _ (World.unchanged _)
  obtain ⟨first,left⟩ := ready.firstFields.2 _ (World.unchanged _)
  obtain ⟨last,right⟩ := ready.secondFields.2 _ (World.unchanged _)
  exact ⟨⟨size,get 0 _ rfl,⟨first,left 0 _ rfl⟩,bound _ _ _,⟨first,left 1 _ rfl⟩,bound _ _ _⟩,
    ⟨size,get 1 _ rfl,⟨last,right 0 _ rfl⟩,bound _ _ _,⟨last,right 1 _ rfl⟩,bound _ _ _⟩,size⟩

end JsProof.Test262.TemporalIntlCalendar
