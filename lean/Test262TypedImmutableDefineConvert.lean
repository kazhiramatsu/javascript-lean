import Test262TypedImmutableDefineBag

/-!
ToPropertyDescriptor runs on each newly built bag. All six HasProperty
operations and all present Gets are replayed with the shared ordinary
object semantics. The resulting partial descriptor is data or generic
and all hooks and extra state are preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open Objects.Properties (Field Hooks Converts Fetch)

variable {S : Type} {o : Object} {h : Heap S} {i : Nat}

def insert (a : ObjectId → Bool) (d : Fields) (f : Field) : Option V → Option Fields
  | none => some d
  | some v => f.fill a d v

theorem step (a : Hooks S) (slot : h.node i = some o) (empty : o.prototype = none)
    (f : Field) (v : Option V) (d next : Fields) (own : o.own f.key = v.map Descriptor.fresh)
    (response : insert (a.callable h) d f v = some next) :
    Fetch a i 1 h d f (.normal next,h) := by
  cases v with
  | none =>
    have eq : d = next := Option.some.inj response
    subst next
    exact .skip (.missing slot own empty)
  | some x =>
    have hit : Search h i f.key 1 (some ⟨i,.fresh x⟩) := .own slot own
    have act : Objects.Read a.call h (.object i) (some (.fresh x)) (.normal x,h) := .data
    have one := Fetch.read (d:=d) (hooks:=a) hit act
    change f.fill (a.callable h) d x = some next at response
    rw [Objects.Properties.consume,response] at one
    exact one

theorem reads (a : Hooks S) (slot : h.node i = some o) (empty : o.prototype = none)
    (e c : Option Bool) (v : Option V) (w : Option Bool)
    (table : ∀ f : Field, o.own f.key = (valueOf ⟨e,c,v,w,none,none⟩ f).map Descriptor.fresh) :
    Converts a i 1 h {} Objects.Properties.order (.normal ⟨e,c,v,w,none,none⟩,h) := by
  let y := Fields.mk e c v w none none
  refine .next (step a slot empty .enumerable (e.map flag) {} {enumerable:=e}
    (table .enumerable) ?_) ?_
  · cases e <;> rfl
  refine .next (step a slot empty .configurable (c.map flag) _
    {enumerable:=e,configurable:=c} (table .configurable) ?_) ?_
  · cases c <;> rfl
  refine .next (step a slot empty .value v _
    {enumerable:=e,configurable:=c,value:=v} (table .value) ?_) ?_
  · cases v <;> rfl
  refine .next (step a slot empty .writable (w.map flag) _ y (table .writable) ?_) ?_
  · cases w <;> rfl
  refine .next (step a slot empty .getter none y y (table .getter) rfl)
    (.next (step a slot empty .setter none y y (table .setter) rfl) ?_)
  have yes : y.valid = true := by
    change (!(y.data && false)) = true
    cases y.data <;> rfl
  have last := Converts.done (hooks:=a) (source:=i) (fuel:=1) (h:=h) (d:=y)
  rw [Objects.Properties.finish,ite_eq_left yes] at last
  exact last

theorem converted (a : Hooks S) (m : Mask) (d : Change) (b : Bool) (s : Text)
    (slot : h.node i = some (bag m d b s)) :
    Objects.Properties.toDescriptor a h 1 (.object i) = some (.normal (edited m d b s),h) :=
  (reads a slot (from_own m d b s .value).1 _ _ _ _ (fields m d b s)).run
end JsProof.Test262.TypedImmutableDefine
