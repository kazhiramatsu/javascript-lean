import Test262TemporalPartialRealm

/-!
Resolve the constructor or from method in the current realm.
Only ISO calendar payloads and UTC zoned payloads enter this fragment.
The argument object is allocated even when a later with call must fail.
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

def extract (f : Family) (s : Source) : Option Stamp :=
  match f,s with
  | .zonedDateTime,.fromText x => ISO.Bounds.read .zonedDateTime x .reject
  | _,_ => s.read f

def usable (f : Family) (s : Source) : Bool :=
  excluded f && (extract f s).any (fun a => a.valid && a.zone.isNone)

inductive Origin (f : Family) (s : Source) (a : Stamp) : Prop
  | ordinary : TemporalRelations.Origin f s a → Origin f s a
  | zoned (x : Text) : f = .zonedDateTime → s = .fromText x →
      ISO.Bounds.Decoded .zonedDateTime x .reject a → Origin f s a

theorem origin {s : Source} {a : Stamp} (hit : extract f s = some a)
    (ok : a.valid = true) : Origin f s a ∧ Suitable f a := by
  unfold extract at hit
  split at hit
  next x =>
    have h := ISO.Bounds.decoded hit
    exact ⟨.zoned _ rfl rfl h,h.brand,(Bool.and_eq_true_iff.mp ok).2⟩
  next =>
    obtain ⟨src,good⟩ := TemporalRelations.origin hit
    exact ⟨.ordinary src,good⟩

open TemporalBuiltin (Resolved ValueSlot PrototypeSlot)

inductive Called (strict : Bool) (r : Realm) (w : World S) (f : Family) :
    Source → Prop
  | ctor {args c} : Resolved strict w.heap r.root c (.ctor f.name) →
      PrototypeSlot w.heap c (r.prototype f) → r.calls c = true → Called strict r w f (.ctor args)
  | fromText {x c fn} : Resolved strict w.heap r.root fn (.method f.name false "from") →
      PrototypeSlot w.heap c (r.prototype f) → ValueSlot w.heap c "from" fn →
      r.calls fn = true → Called strict r w f (.fromText x)

theorem called (strict : Bool) (h : Namespace r w f) (s : Source) : Called strict r w f s := by
  obtain ⟨c,fn,base,proto,fromFn,make,convert⟩ := h
  cases s with
  | ctor => exact .ctor (TemporalBuiltin.resolved strict (.ctor base)) proto make
  | fromText =>
    exact .fromText (TemporalBuiltin.resolved strict (.method base fromFn))
      proto fromFn convert

structure Constructed (strict : Bool) (r : Realm) (w : World S) (f : Family)
    (s : Source) (i : ObjectId) (t : World S) : Prop where
  invocation : Called strict r w f s
  reads : ∃ a, extract f s = some a ∧ Origin f s a ∧ Suitable f a ∧ a.valid = true ∧ a.zone = none ∧
    TemporalRound.Created r w (TemporalRelations.point a) i t
  ready : Ready r t f i
  permitted : excluded f = true

theorem construct (strict : Bool) (live : Home r e f w) {s : Source}
    (ok : usable g s = true) : ∃ i t, Constructed strict r w g s i t ∧ w.extendsHeap t := by
  obtain ⟨allowed,hit⟩ := Bool.and_eq_true_iff.mp ok
  cases seen : extract g s with
  | none => rw [seen] at hit; cases hit
  | some a =>
    rw [seen,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] at hit
    obtain ⟨read,good⟩ := origin seen hit.1
    obtain ⟨i,t,made,held,ext⟩ := TemporalRound.create r w
      (p := TemporalRelations.point a) good.valid
    refine ⟨_,_,⟨called strict (live.classes g allowed) _,⟨a,seen,read,good,hit.1,hit.2,made⟩,
      ?_,allowed⟩,ext⟩
    rw [← good.brand]
    exact held.ready

end JsProof.Test262.TemporalPartial
