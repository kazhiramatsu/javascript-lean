import Test262TemporalIntlCalendarArray

/-!
Materialize the Temporal declarations once, before either assertion.
A Duration.compare invocation will copy the original operands independently
on every iteration.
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

inductive Refs where
  | none
  | one (id : ObjectId)
  | pair (i j : ObjectId) (d e : Duration)

inductive Held (r : Realm) (w : World S) : Params → Refs → Prop where
  | fromBag {f} : Held r w (.fromBag f) .none
  | replace {p i} : Ready r w p.family i → Held r w (.replace p) (.one i)
  | rounding {p tot i} : Ready r w .duration i → Held r w (.rounding p tot) (.one i)
  | compare {a b i j d e} : Stored r w i (.duration d) → Stored r w j (.duration e) →
      Held r w (.compare a b) (.pair i j d e)

theorem Held.later {r : Realm} {w t : World S} {p ids} (h : Held r w p ids)
    (e : w.extendsHeap t) : Held r t p ids := by
  cases h with
  | fromBag => exact .fromBag
  | replace ready => exact .replace (ready.preserved e)
  | rounding ready => exact .rounding (ready.preserved e)
  | compare x y => exact .compare (x.keep e) (y.keep e)

structure Built (strict : Bool) (r : Realm) (label : String) (p : Input)
    (w : World S) (v : Payload) (i : ObjectId) (t : World S) : Prop where
  ctor : Resolved strict w.heap r.root r.ctor (.ctor p.family.name)
  prototype : Reads w.heap r.ctor (key "prototype") (.object (r.prototype p.family))
  input : p.Valid v
  result : Make r w v i t
  name : TemporalBuiltin.Bound strict label i
  stored : Stored r t i v

inductive Setup (strict : Bool) (r : Realm) (w : World S) :
    Params → Refs → World S → Prop where
  | fromBag {f} : Setup strict r w (.fromBag f) .none w
  | replace {x i t v} : Built strict r "instance" x w v i t →
      Setup strict r w (.replace x) (.one i) t
  | rounding {x i d t tot} : Built strict r "duration" x w (.duration d) i t →
      Setup strict r w (.rounding x tot) (.one i) t
  | compare {x y i j d e u t} : Built strict r "duration1" x w (.duration d) i u →
      Built strict r "duration2" y u (.duration e) j t →
      Setup strict r w (.compare x y) (.pair i j d e) t

variable {S : Type} {w : World S} {s : Site} {r : Realm} {a : Intrinsics}
  {x : Input} {v : Payload} {p : Params}

theorem build (strict : Bool) (pre : Live r a s w) (label : String) (input : x.Valid v)
    (same : v.family = s.family) :
    ∃ i t, Built strict r label x w v i t ∧ w.extendsHeap t := by
  obtain ⟨i,t,act,seen,ext⟩ := allocate r w input.2.2.2
  have fam := input.2.2.1.symm.trans same
  refine ⟨i,t,⟨?_,?_,input,act,TemporalBuiltin.bound _ _ _,seen⟩,ext⟩
  · rw [fam]; exact resolved _ (.ctor pre.owner)
  · rw [fam]; exact HasSlot.read pre.prototype

theorem evaluated {α : Type} {o : Option α} (ok : o.isSome = true) : ∃ v, o = some v := by
  cases o with
  | none => cases ok
  | some v => exact ⟨v,rfl⟩

theorem setup (strict : Bool) (pre : Live r a p.site w) (ok : p.ok = true) :
    ∃ ids t, Setup strict r w p ids t ∧ Held r t p ids ∧ w.extendsHeap t := by
  cases p with
  | fromBag f => exact ⟨_,_,.fromBag,.fromBag,World.unchanged _⟩
  | replace x =>
    obtain ⟨v,eq⟩ := evaluated (o := x.evaluate) ok
    have valid := TemporalConstruct.valid eq
    obtain ⟨i,t,built,ext⟩ := build strict pre "instance" valid valid.2.2.1
    have ready := built.stored.ready
    rw [valid.2.2.1] at ready
    exact ⟨_,_,.replace built,.replace ready,ext⟩
  | rounding x tot =>
    obtain ⟨d,eq⟩ := evaluated (o := TemporalDurationOperand.value x) ok
    have valid := (TemporalDurationOperand.duration eq).2
    obtain ⟨i,t,built,ext⟩ := build strict pre "duration" valid rfl
    exact ⟨_,_,.rounding built,.rounding built.stored.ready,ext⟩
  | compare x y =>
    rw [Params.ok,Bool.and_eq_true] at ok
    obtain ⟨d,eq⟩ := evaluated ok.1
    obtain ⟨e,other⟩ := evaluated ok.2
    obtain ⟨i,u,left,wu⟩ := build strict pre "duration1" (TemporalDurationOperand.duration eq).2 rfl
    obtain ⟨j,t,right,ut⟩ := build strict (pre.later wu) "duration2"
      (TemporalDurationOperand.duration other).2 rfl
    exact ⟨_,_,.compare left right,.compare (left.stored.keep ut) right.stored,World.append wu ut⟩

end JsProof.Test262.TemporalIntlCalendar
