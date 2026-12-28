import Test262TemporalYearIncludes
import ObjectArrayDenseLookup

/-!
The realm supplies the ordinary data properties for Temporal.*.from
and Array.prototype.includes. The calendar result instead uses the
inherited accessor on its original receiver. These properties are stable
under appending a property bag, a dense table or a branded date.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key ascii)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalTypes (Clean)
open TemporalBrand (keeps)

structure Realm extends base : TemporalInvalid.Realm where
  getter : ObjectId
  includes : ObjectId

def Program.target (p : Program) :=
  TemporalBuiltin.Target.method p.kind.family.name false "from"

def Program.known (p : Program) :=
  p.target.admitted && TemporalGetter.registered p.property.name (TemporalAPI.getters p.kind.family.name)

structure Live (r : Realm) (p : Program) (w : World S) : Prop where
  clean : Clean r.base w
  root : ValueSlot w.heap r.root p.kind.family.name r.ctor
  method : ValueSlot w.heap r.ctor "from" r.fn
  prototype : PrototypeSlot w.heap r.ctor (r.prototype p.kind.family)
  field : IntrinsicOwn.HasSlot w.heap (r.prototype p.kind.family)
    (key p.property.name) (TemporalGetter.field r.getter)
  search : ValueSlot w.heap r.arrayProto "includes" r.includes
  calls : r.calls r.fn = true ∧ r.calls r.getter = true ∧ r.calls r.includes = true

variable {S : Type} {w t : World S} {r : Realm} {p : Program}

theorem Live.keep (h : Live r p w) (e : w.extendsHeap t) : Live r p t :=
  ⟨h.clean.preserved e,keeps e h.root,keeps e h.method,keeps e h.prototype,
    keeps e h.field,keeps e h.search,h.calls⟩

theorem Live.lookup (h : Live r p w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target :=
  TemporalBuiltin.resolved strict (.method h.root h.method)

namespace Example
open TemporalInvalid.Example (box)

def realm : Realm :=
  ⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 8 || i == 9⟩,6,7⟩,8,9⟩

def ctor := (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 5) true false true)

def field (p : Program) :=
  ({prototype := some 1} : Object).put (key p.property.name) (TemporalGetter.field 8)

def world (p : Program) : World Unit :=
  ⟨⟨[box p.kind.family.name 3,{},box "includes" 9,ctor,field p,{},
      box "constructor" 7,{},{},{}],()⟩,fun _ => none,0⟩

theorem live (p : Program) : Live realm p (world p) := by
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,Object.own_put _ _ _⟩,
    ⟨ctor,rfl,rfl⟩,⟨field p,rfl,Object.own_put _ _ _⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl⟩

end Example

end JsProof.Test262.TemporalYear
