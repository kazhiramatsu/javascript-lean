import ObjectTemporalCarryCompute
import Test262TemporalResolution

/-!
Allocate the options object in source order. The absent increment
requires a real prototype-chain miss. The four reads are shared by
calendar and time results.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCarry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {strict since : Bool} {p : Params} {xs : List Literal}
open TemporalPrecision (Entries)

def amount (p : Params) : Entries :=
  match p.amount with
  | none => []
  | some n => [(.roundingIncrement,.primitive (.number (.ofNat n)))]

def options (p : Params) : Bag :=
  .literal ((.roundingMode,.primitive (.text p.mode)) :: (amount p ++
    [(.smallestUnit,.primitive (.text p.smallest)),(.largestUnit,.primitive (.text p.largest))]))

def Reads (w : World S) (i : ObjectId) (p : Params) :=
  let x := options p
  Seen w i x .largestUnit ∧ x.lookup .largestUnit = .primitive (.text p.largest) ∧
    Seen w i x .roundingIncrement ∧
      x.lookup .roundingIncrement = ((p.amount.map fun n =>
        Objects.Value.primitive (.number (.ofNat n))).getD .undef) ∧
    Seen w i x .roundingMode ∧ x.lookup .roundingMode = .primitive (.text p.mode) ∧
    Seen w i x .smallestUnit ∧ x.lookup .smallestUnit = .primitive (.text p.smallest)

theorem read (clean : Pristine r fn w) (heap : w.heap.node i = some ((options p).object r fn)) :
    Reads w i p := by
  have seen := TemporalPrecision.visible clean heap
  obtain ⟨_,_,_,opt⟩ := p
  cases opt <;> exact ⟨seen _,rfl,seen _,rfl,seen _,rfl,seen _,rfl⟩

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point) (i j : ObjectId)
    (since : Bool) (p : Params) (d : Duration) (w : World S) (id : ObjectId) (z : World S) :
    Prop where
  pair : Pair r w a b i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a since).target
  callable : r.calls r.fn = true
  method : TemporalInvalid.MemberLookup r (site a since) w i
  eval : ∃ key t u v, TemporalPrecision.Setup r fn (options p) w b key t u v ∧
    TemporalInvalid.Enters (site a since) t i [.object j,.object key] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧ Reads v key p ∧
    Carry.Difference since p a.payload b.payload d ∧ Created r v ⟨.duration d,0⟩ id z
  result : Held r z ⟨.duration d,0⟩ id

theorem call (strict : Bool) (live : Live r (site a since) w) (clean : Pristine r fn w)
    (pair : Pair r w a b i j) (valid : b.payload.valid = true)
    {d} (diff : Carry.Difference since p a.payload b.payload d) :
    ∃ id z, Call strict r fn a b i j since p d w id z ∧ w.extendsHeap z := by
  have member : (site a since).op.proto = true := by cases since <;> rfl
  have found := pair.left.ready.method live member
  obtain ⟨opt,t,u,v,setup⟩ := TemporalPrecision.prepare r fn (options p) w valid
  have held := pair.more setup.before
  have enter := TemporalInvalid.enters (s := site a since) held.left.ready [.object j,.object opt]
  have wv := World.append setup.before setup.after
  have seen := read (clean.more wv) setup.options
  obtain ⟨k,z,made,heldD,vz⟩ := TemporalRound.create r v (p := ⟨.duration d,0⟩) diff.valid
  exact ⟨_,_,⟨pair,live.resolved strict,live.callable,found,⟨_,_,_,_,setup,enter,
    held.left.slot,held.right.slot,seen,diff,made⟩,heldD⟩,World.append wv vz⟩

end JsProof.Test262.TemporalCarry
