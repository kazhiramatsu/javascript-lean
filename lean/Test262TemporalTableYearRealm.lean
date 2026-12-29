import Test262TemporalTableYearFields

/-!
A daysInYear client needs the constructor and its from operation, the
inherited day-count accessor and the Object.entries iterator operations.
It does not call a date's string conversion method.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal
open TemporalMonth (Realm EntryTools)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalBrand (keeps)
open GeneratorMeta (key)

structure Live (r : Realm) (p : Program) (w : World S) : Prop where
  clean : TemporalTypes.Clean r.base w
  root : ValueSlot w.heap r.root p.kind.family.name r.ctor
  op : ValueSlot w.heap r.ctor "from" r.fn
  prototype : PrototypeSlot w.heap r.ctor (r.prototype p.kind.family)
  field : IntrinsicOwn.HasSlot w.heap (r.prototype p.kind.family)
    (key "daysInYear") (TemporalGetter.field r.getter)
  tools : EntryTools r w
  calls : r.calls r.fn = true ∧ r.calls r.getter = true

variable {S : Type} {w t : World S} {r : Realm} {p : Program}

theorem Live.keep (h : Live r p w) (e : w.extendsHeap t) : Live r p t :=
  ⟨h.clean.preserved e,keeps e h.root,keeps e h.op,keeps e h.prototype,
    keeps e h.field,h.tools.keep e,h.calls⟩

theorem Live.lookup (h : Live r p w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target :=
  TemporalBuiltin.resolved strict (.method h.root h.op)

namespace Example
open TemporalInvalid.Example (box)
open TemporalMonth.Example (realm arrayProto cursor parent)

def field :=
  ({prototype := some 1} : Object).put (key "daysInYear") (TemporalGetter.field 8)

def world (p : Program) : World Unit :=
  ⟨⟨[box p.kind.family.name 3,{},arrayProto,TemporalYear.Example.ctor,field,{},
      box "constructor" 7,{},{},{},box "entries" 11,{},{},cursor,{},parent],()⟩,fun _ => none,3⟩

theorem live (p : Program) : Live realm p (world p) := by
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨TemporalYear.Example.ctor,rfl,Object.own_put _ _ _⟩,
    ⟨TemporalYear.Example.ctor,rfl,rfl⟩,⟨field,rfl,Object.own_put _ _ _⟩,
    ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨arrayProto,rfl,Object.own_put _ _ _⟩,
      ⟨cursor,parent,{},rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

end Example
end JsProof.Test262.TemporalTable.Years
