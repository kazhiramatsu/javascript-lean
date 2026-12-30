import Test262TemporalWeekGridRealm

/-!
Before creating the observed receiver, evaluate the optional PlainDateTime constructor or from method, allocate its instance, look up the inherited conversion and pass the receiver brand check with UTC.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalStringPrecision (Bound bound)
variable {e : Extra} {src : Source}
open TemporalBuiltin (Resolved resolved)

def FromPlain (s : Bool) (r : Realm) (e : Extra) (w : World S) : Source → Prop
  | .construct _ => Resolved s w.heap r.root e.ctor (.ctor "PlainDateTime") ∧
      IntrinsicOwn.Reads w.heap e.ctor (key "prototype") (.object (r.proto .dateTime))
  | .fromISO _ _ => Resolved s w.heap r.root e.factory (.method "PlainDateTime" false "from")

theorem fromPlain (live : Links r e w) (strict : Bool) (src : Source) :
    FromPlain strict r e w src := by
  cases src with
  | construct => exact ⟨resolved _ (.ctor live.ctor),IntrinsicOwn.HasSlot.read live.prototype⟩
  | fromISO => exact resolved _ (.method live.ctor live.fromString)

def utc : List V := [.primitive (.text ISO.utcId)]

structure Projected (strict : Bool) (r : Realm) (e : Extra) (src : Source)
    (v : Payload) (w t : World S) (i : ObjectId) : Prop where
  source : src.family = .dateTime
  lookup : FromPlain strict r e w src
  create : w.create r.proto v = some (i,t)
  made : World.Created w r.proto v i t
  method : ∀ call, Get call t.heap i (key "toZonedDateTime") (.object i) 2
    (.normal (.object e.method),t.heap)
  called : ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
    Objects.Temporal.enter t.slots (.require .dateTime) (.object i) utc t.heap next =
      next i utc t.heap

theorem projectUTC (s : Bool) (h : Links r e w) (old : Converted src v)
    (family : v.family = .dateTime) :
    ∃ t i, Projected s r e src v w t i ∧ w.extendsHeap t := by
  obtain ⟨i,t,run,made⟩ := World.created w r.proto old.spec.2
  have ext := made.2.2.2.2.2.2
  have node := made.2.2.1
  have slot := made.2.2.2.2.1
  rw [family] at node slot
  refine ⟨_,_,⟨old.spec.1.symm.trans family,fromPlain h s src,run,made,?_,accepted slot _ _⟩,ext⟩
  obtain ⟨_,proto,field⟩ := (h.keep ext).method
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own proto field),Objects.Read.data⟩

def Before (strict : Bool) (r : Realm) (e : Extra) (x : Receiver)
    (v : Payload) (w u : World S) :=
  if x.utc then ∃ i, Projected strict r e x.input v w u i
  else Lookup strict r w x.input ∧ u = w

theorem before (strict : Bool) (home : Home r e s w) (old : Converted x.input v)
    (form : Origin x.utc v y) (family : x.family = s.family) :
    ∃ u, Before strict r e x v w u ∧ w.extendsHeap u := by
  rw [Receiver.family] at family
  cases projected : x.utc with
  | false =>
    rw [projected] at family
    refine ⟨w,?_,World.unchanged _⟩
    rw [Before,projected]
    exact ⟨home.live.lookup _ _ family,rfl⟩
  | true =>
    rw [projected] at family form
    cases form
    obtain ⟨u,i,p,ext⟩ := projectUTC strict (home.link family.symm) old rfl
    refine ⟨u,?_,ext⟩
    rw [Before,projected]
    exact ⟨i,p⟩

end JsProof.Test262.TemporalWeekGrid
