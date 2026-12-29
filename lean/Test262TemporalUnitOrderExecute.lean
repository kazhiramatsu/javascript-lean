import ObjectTemporalUnitOrderPairs
import Test262TemporalPrecisionEnv

/-!
An iteration allocates a fresh options object, reads two branded
operands and makes four ordinary Gets in the prescribed order.
After the joint check, assert.throws must catch a fresh RangeError
whose constructor is the original realm's. The next iteration runs
in the extended heap, including all previously allocated objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalUnitOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Options (Group)
open Objects.Temporal.UnitOrder
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)

def options (large small : Text) : Bag :=
  .literal [(.smallestUnit,.primitive (.text small)),(.largestUnit,.primitive (.text large))]

variable {S : Type} {w t u v z : World S} {r : Realm} {fn i j id : ObjectId}
  {a b : Point} {g : Group} {xs : List Text} {since strict : Bool} {ij : Nat × Nat}

/-- The two absent fields select increment 1 and truncation. -/
structure Reads (w : World S) (id : ObjectId) (large small : Text) : Prop where
  largest : Seen w id (options large small) .largestUnit
  amount : Seen w id (options large small) .roundingIncrement
  rounding : Seen w id (options large small) .roundingMode
  smallest : Seen w id (options large small) .smallestUnit
  values : (options large small).lookup .largestUnit = .primitive (.text large) ∧
    (options large small).lookup .roundingIncrement = .undef ∧
    (options large small).lookup .roundingMode = .undef ∧
    (options large small).lookup .smallestUnit = .primitive (.text small)

theorem reads (clean : Pristine r fn w)
    (node : w.heap.node id = some ((options large small).object r fn)) :
    Reads w id large small := by
  have gets := TemporalPrecision.visible clean node
  exact ⟨gets _,gets _,gets _,gets _,rfl,rfl,rfl,rfl⟩

structure Attempt (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point) (i j : ObjectId)
    (since : Bool) (g : Group) (xs : List Text) (ij : Nat × Nat) (w z : World S) : Prop where
  held : Pair r w a b i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a since).target
  callable : r.calls r.fn = true
  lookup : TemporalInvalid.MemberLookup r (site a since) w i
  plan : Options.readOrder .difference a.payload.family = some (Options.diff g)
  run : ∃ large small opt t u v big little,
    UnitOrder.lookup xs ij.1 = some large ∧ UnitOrder.lookup xs ij.2 = some small ∧
    TemporalPrecision.Setup r fn (options large small) w b opt t u v ∧
    TemporalInvalid.Enters (site a since) t i [.object j,.object opt] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    Reads v opt large small ∧ Rejected g small large little big ∧
    TemporalInvalid.Caught r v z

theorem attempt (strict : Bool) (live : Live r (site a since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (valid : b.payload.valid = true) (scope : group a.payload.family = some g)
    (test : Test g xs ij) :
    ∃ z, Attempt strict r fn a b i j since g xs ij w z ∧ w.extendsHeap z := by
  obtain ⟨small,large,little,big,first,second,bad⟩ := test
  have member : (site a since).op.proto = true := by cases since <;> rfl
  have found := TemporalInvalid.Ready.method (s := site a since) pair.left.ready live member
  obtain ⟨id,t,u,v,setup⟩ := TemporalPrecision.prepare r fn (options large small) w valid
  have entry := pair.more setup.before
  have enter := TemporalInvalid.enters (s := site a since) entry.left.ready [.object j,.object id]
  have wv := World.append setup.before setup.after
  have seen := reads (clean.more wv) setup.options
  obtain ⟨z,caught,vz⟩ := TemporalInvalid.caught (live.preserved wv)
  exact ⟨_,⟨pair,live.resolved strict,live.callable,found,order scope,large,small,id,t,u,v,big,little,
    first,second,setup,enter,entry.left.slot,entry.right.slot,seen,bad,caught⟩,World.append wv vz⟩

inductive Loop (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point) (i j : ObjectId)
    (since : Bool) (g : Group) (xs : List Text) :
    List (Nat × Nat) → World S → World S → Prop where
  | done {w : World S} : Loop strict r fn a b i j since g xs [] w w
  | next {ij : Nat × Nat} {w t z : World S} : Attempt strict r fn a b i j since g xs ij w t →
      Loop strict r fn a b i j since g xs more t z →
      Loop strict r fn a b i j since g xs (ij::more) w z

theorem loop (strict : Bool) (live : Live r (site a since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (valid : b.payload.valid = true) (scope : group a.payload.family = some g)
    {ls : List (Nat × Nat)} (tests : ∀ p, p ∈ ls → Test g xs p) :
    ∃ z, Loop strict r fn a b i j since g xs ls w z ∧ w.extendsHeap z := by
  induction ls generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons p ps ih =>
    obtain ⟨t,current,wt⟩ := attempt strict live clean pair valid scope (tests p (.head _))
    obtain ⟨z,rest,tz⟩ := ih (live.preserved wt) (clean.more wt) (pair.more wt)
      (fun e mem => tests e (.tail _ mem))
    exact ⟨_,.next current rest,World.append wt tz⟩

end JsProof.Test262.TemporalUnitOrder
