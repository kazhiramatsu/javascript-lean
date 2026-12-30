import Test262TemporalPartialFields

/-!
A single world for all six updateable Temporal families. The argument
may come from another constructor or factory in the same namespace.
All methods, prototypes and exception constructors have distinct ids
in the witness. The general proof uses only the slots it observes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalBrand (keeps)

def site (f : Family) : Site := ⟨f,.withFields⟩

def Namespace (r : Realm) (w : World S) (f : Family) :=
  ∃ ctor fromFn, ValueSlot w.heap r.root f.name ctor ∧
    PrototypeSlot w.heap ctor (r.prototype f) ∧
    ValueSlot w.heap ctor "from" fromFn ∧ r.calls ctor = true ∧ r.calls fromFn = true

def ArrayClean (r : Realm) (w : World S) :=
  ∃ o, w.heap.node r.arrayProto = some o ∧ o.prototype = some r.objectProto ∧
    ∀ k : Part, o.own k.key = none

structure Home (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) : Prop where
  global : Global r e (site f) w
  clean : Clean r w
  arrays : ArrayClean r w
  classes : ∀ g, excluded g = true → Namespace r w g

theorem Home.more (h : Home r e f w) (ext : w.extendsHeap t) : Home r e f t := by
  obtain ⟨o,node,data⟩ := h.arrays
  refine ⟨h.global.preserved ext,h.clean.preserved ext,⟨o,(ext.2 _ _ node).1,data⟩,?_⟩
  intro g allowed
  obtain ⟨ctor,fn,a,b,c,ok⟩ := h.classes g allowed
  exact ⟨ctor,fn,keeps ext a,keeps ext b,keeps ext c,ok⟩

namespace Initial
open TemporalInvalid.Example (box)
def kinds : List Family := [.date,.time,.dateTime,.yearMonth,.monthDay,.zonedDateTime]
def slot : Family → Nat
  | .date => 0 | .time => 1 | .dateTime => 2
  | .yearMonth => 3 | .monthDay => 4 | .zonedDateTime => 5
  | _ => 6

def realm (f : Family) : Realm :=
  ⟨⟨0,1,2,3+slot f,fun g => 9+slot g,21+slot f,
    fun i => (3 ≤ i && i < 9) || (15 ≤ i && i < 27) || i == 28 || i == 30 || (32 ≤ i && i < 47)⟩,27,28⟩

def err : TypeErrorInfo := ⟨29,30⟩

def root : Object :=
  kinds.foldl (fun o g => o.put (key g.name) (.data (.object (3+slot g)) true false true)) (box "Now" 31)

def clock : Object :=
  let iso := box "plainDateISO" 32
  let time := iso.put (key "plainTimeISO") (.data (.object 33) true false true)
  time.put (key "plainDateTimeISO") (.data (.object 34) true false true)

def ctor (g : Family) :=
  (TemporalBuiltin.Example.owner (9+slot g)).put (key "from")
    (.data (.object (15+slot g)) true false true)

def methodsFor (g : Family) : Object :=
  let base := box "with" (21+slot g)
  let getter := base.put (key "calendarId") (.accessor (some (41+slot g)) none false true)
  match g with
  | .date | .dateTime | .zonedDateTime =>
    getter.put (key "withCalendar") (.data (.object (35+slot g)) true false true)
  | .monthDay | .yearMonth => getter
  | _ => base

def world : World Unit :=
  let methods := kinds.map methodsFor
  let objects := [root,{}, {prototype := some 1}] ++ kinds.map ctor ++ methods ++
    List.replicate 12 ({} : Object) ++ [box "constructor" 28,{},box "constructor" 30,{},clock,{},{},{}] ++
    List.replicate 12 ({} : Object)
  ⟨⟨objects,()⟩,fun _ => none,0⟩

theorem registered (f g : Family) (ok : excluded g = true) : Namespace (realm f) world g := by
  refine ⟨3+slot g,15+slot g,⟨root,rfl,?_⟩,⟨ctor g,?_,?_⟩,⟨ctor g,?_,Object.own_put _ _ _⟩,?_,?_⟩
  all_goals cases g <;> first | rfl | cases ok

theorem live (f : Family) (ok : excluded f = true) : Home (realm f) err f world := by
  refine ⟨⟨⟨⟨root,rfl,?_⟩,⟨ctor f,?_,?_⟩,⟨methodsFor f,?_,?_⟩,?_,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,by change 30 ≠ 28; decide⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩,registered f⟩
  all_goals cases f <;> first | rfl | cases ok
end Initial

end JsProof.Test262.TemporalPartial
