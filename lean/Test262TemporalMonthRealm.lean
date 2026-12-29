import Test262TemporalMonthBag
import ObjectExoticPrimitive

/-!
The same inherited accessor and string method are used on every date.
Object.entries and the array iterator are ordinary callable properties.
The relevant slots are stable under heap extension.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
open TemporalBrand (keeps)

structure Realm extends base : TemporalInvalid.Realm where
  getter : ObjectId
  printer : ObjectId
  objectCtor : ObjectId
  entries : ObjectId
  values : ObjectId
  iterProto : ObjectId
  iterParent : ObjectId
  next : ObjectId

def Program.target (p : Program) :=
  TemporalBuiltin.Target.method p.kind.family.name false "from"

def Program.known (p : Program) := p.target.admitted &&
  TemporalGetter.registered "daysInMonth" (TemporalAPI.getters p.kind.family.name)

def method (id : ObjectId) := Descriptor.data (.object id) true false true

-- Symbol.toPrimitive has id 1 and Symbol.iterator has id 2 in this realm.
structure EntryTools (r : Realm) (w : World S) : Prop where
  entries : ValueSlot w.heap r.objectCtor "entries" r.entries
  iterator : HasSlot w.heap r.arrayProto (.symbol 2) (method r.values)
  cursor : ∃ a b c, w.heap.node r.iterProto = some a ∧ w.heap.node r.iterParent = some b ∧
    w.heap.node r.objectProto = some c ∧ a.prototype = some r.iterParent ∧
    b.prototype = some r.objectProto ∧ c.prototype = none ∧
    a.own (key "next") = some (method r.next) ∧ a.own (key "return") = none ∧
    b.own (key "return") = none ∧ c.own (key "return") = none ∧ r.calls r.next = true
  callable : r.calls r.entries = true ∧ r.calls r.values = true

theorem EntryTools.keep {w t : World S} {r : Realm} (h : EntryTools r w) (e : w.extendsHeap t) :
    EntryTools r t := by
  obtain ⟨a,b,c,n,m,j,ok⟩ := h.cursor
  exact ⟨keeps e h.entries,keeps e h.iterator,
    ⟨a,b,c,(e.2 _ _ n).1,(e.2 _ _ m).1,(e.2 _ _ j).1,ok⟩,h.callable⟩

structure Live (r : Realm) (p : Program) (w : World S) : Prop where
  clean : TemporalTypes.Clean r.base w
  freeYears : ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧
    o.own (Assign.indexKey p.a.year) = none ∧ o.own (Assign.indexKey p.b.year) = none
  root : ValueSlot w.heap r.root p.kind.family.name r.ctor
  op : ValueSlot w.heap r.ctor "from" r.fn
  prototype : PrototypeSlot w.heap r.ctor (r.prototype p.kind.family)
  field : HasSlot w.heap (r.prototype p.kind.family)
    (key "daysInMonth") (TemporalGetter.field r.getter)
  display : ∃ o b, w.heap.node (r.prototype p.kind.family) = some o ∧
    o.own Conversion.toStringKey = some (method r.printer) ∧
    o.own (.symbol 1) = none ∧ o.prototype = some r.objectProto ∧
    w.heap.node r.objectProto = some b ∧ b.own (.symbol 1) = none ∧ b.prototype = none
  tools : EntryTools r w
  calls : r.calls r.fn = true ∧ r.calls r.getter = true ∧ r.calls r.printer = true

variable {S : Type} {w t : World S} {r : Realm} {p : Program}

theorem Live.keep (h : Live r p w) (e : w.extendsHeap t) : Live r p t := by
  obtain ⟨o,b,node,a,l,k,root,s,v⟩ := h.display
  obtain ⟨q,hit,blank⟩ := h.freeYears
  exact ⟨h.clean.preserved e,⟨q,(e.2 _ _ hit).1,blank⟩,keeps e h.root,keeps e h.op,keeps e h.prototype,
    keeps e h.field,⟨o,b,(e.2 _ _ node).1,a,l,k,(e.2 _ _ root).1,s,v⟩,
    h.tools.keep e,h.calls⟩

theorem Live.lookup (h : Live r p w) (strict : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target :=
  TemporalBuiltin.resolved strict (.method h.root h.op)

namespace Example
open TemporalInvalid.Example (box)

def realm : Realm :=
  ⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || (7 ≤ i && i ≤ 12) || i == 14⟩,6,7⟩,8,9,10,11,12,13,15,14⟩

def field :=
  (({prototype := some 1} : Object).put Conversion.toStringKey (method 9)).put
    (key "daysInMonth") (TemporalGetter.field 8)

def arrayProto := ({prototype := some 1} : Object).put (.symbol 2) (method 12)

def cursor := ({prototype := some 15} : Object).put (key "next") (method 14)
def parent : Object := {prototype := some 1}

def world (p : Program) : World Unit :=
  ⟨⟨[box p.kind.family.name 3,{},arrayProto,TemporalYear.Example.ctor,field,{},
      box "constructor" 7,{},{},{},box "entries" 11,{},{},cursor,{},parent],()⟩,fun _ => none,3⟩

theorem live (p : Program) : Live realm p (world p) := by
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,rfl,rfl⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨TemporalYear.Example.ctor,rfl,Object.own_put _ _ _⟩,
    ⟨TemporalYear.Example.ctor,rfl,rfl⟩,⟨field,rfl,Object.own_put _ _ _⟩,
    ⟨field,{},rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,
    ⟨arrayProto,rfl,Object.own_put _ _ _⟩,
    ⟨cursor,parent,{},rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

end Example

end JsProof.Test262.TemporalMonth
