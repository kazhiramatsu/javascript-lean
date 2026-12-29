import Test262TemporalBoundaryPair
import Test262TemporalEndRealm

/-!
The date methods and the duration constructor share a namespace. An
ordinary property lookup on the duration prototype resolves negated.
The duration and date prototypes need distinct identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)

structure Host extends parent : TemporalEnd.Realm where
  duration : ObjectId
  durationProto : ObjectId
  negate : ObjectId
  add : ObjectId
  subtract : ObjectId
  valuesId : ObjectId
  iterProto : ObjectId
  nextId : ObjectId

def Host.op (r : Host) (sub : Bool) := if sub then r.subtract else r.add

structure Live (r : Host) (p : Params) (w : World S) : Prop where
  fields : TemporalEnd.Valid r.parent p w
  first : ValueSlot w.heap r.root "Duration" r.duration
  second : PrototypeSlot w.heap r.duration r.durationProto
  negate : ValueSlot w.heap r.durationProto "negated" r.negate
  separate : r.durationProto ≠ r.prototype p.kind.family
  callable : r.calls r.duration = true ∧ r.calls r.negate = true
  method : ∀ sub, ValueSlot w.heap (r.prototype p.kind.family) (Parser.method sub) (r.op sub) ∧
    r.calls (r.op sub) = true

variable {S : Type} {w t : World S} {r : Host} {p : Params}

theorem Live.keep (h : Live r p w) (ex : w.extendsHeap t) : Live r p t :=
  ⟨h.fields.keep ex,TemporalBrand.keeps ex h.first,TemporalBrand.keeps ex h.second,
    TemporalBrand.keeps ex h.negate,h.separate,h.callable,
    fun sub => ⟨TemporalBrand.keeps ex (h.method sub).1,(h.method sub).2⟩⟩

theorem Live.resolved (h : Live r p w) (strict sub : Bool) :
    TemporalBuiltin.Resolved strict w.heap r.root (r.op sub)
      (.method p.kind.family.name true (Parser.method sub)) ∧
    TemporalBuiltin.Resolved strict w.heap r.root r.duration (.ctor "Duration") ∧
    TemporalBuiltin.Resolved strict w.heap r.root r.negate (.method "Duration" true "negated") :=
  ⟨TemporalBuiltin.resolved strict (.member h.fields.live.global.site.first
    h.fields.live.global.site.second (h.method sub).1),TemporalBuiltin.resolved strict (.ctor h.first),
    TemporalBuiltin.resolved strict (.member h.first h.second h.negate)⟩

namespace Example
open TemporalInvalid.Example (box)
open TemporalMerge.Example (ctor)

def realm : Host :=
  ⟨⟨⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 ||
    i == 10 || i == 11 || i == 12 || i == 13 || i == 15 || i == 16 || i == 17 || i == 18 || i == 20⟩,
    6,7⟩,⟨8,9⟩,10⟩,11,12⟩,13,14,15,16,17,18,19,20⟩

def prototype :=
  (TemporalEnd.Example.prototype.put (key "add") (.data (.object 16) true false true)).put
    (key "subtract") (.data (.object 17) true false true)

def root (p : Params) :=
  (box "Duration" 13).put (key p.kind.family.name) (.data (.object 3) true false true)

def arrayProto : Object :=
  ({prototype := some 1} : Object).put (.symbol 2) (.data (.object 18) true false true)

def world (p : Params) : World Unit :=
  ⟨⟨[root p,{},arrayProto,ctor,prototype,{},box "constructor" 7,{},box "constructor" 9,{},{},{},{},
      TemporalBuiltin.Example.owner 14,box "negated" 15,{},{},{},{},box "next" 20,{}],()⟩,fun _ => none,0⟩

theorem live (p : Params) : Live realm p (world p) := by
  refine ⟨⟨⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨⟨?_,?_,?_,rfl,?_⟩,?_,by decide⟩,?_,rfl⟩,
    ⟨⟨prototype,rfl,rfl⟩,rfl⟩,⟨⟨prototype,rfl,rfl⟩,rfl⟩⟩,?_,?_,?_,?_,⟨rfl,rfl⟩,?_⟩
  · exact ⟨root p,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,rfl⟩
  · exact ⟨prototype,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,Object.own_put _ _ _⟩
  · refine ⟨root p,rfl,?_⟩
    obtain ⟨s,k⟩ := p
    cases k <;> rfl
  · exact ⟨TemporalBuiltin.Example.owner 14,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · change (14 : Nat) ≠ 4
    decide
  · intro sub
    cases sub <;> exact ⟨⟨prototype,rfl,rfl⟩,rfl⟩

end Example

end JsProof.Test262.TemporalBoundary
