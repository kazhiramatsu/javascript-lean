import Test262TemporalDeltaCase

/-!
Both operands have a branded instance in the same realm. The
arguments expression allocates the option bag before the conversion of
the second operand. That conversion reads only internal slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalDelta
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created Args Settings)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w t v z : World S} {r : Realm} {i j : ObjectId}
  {a b : Point} {m : Mode} {since hours strict : Bool}

structure Pair (r : Realm) (w : World S) (a b : Point) (i j : ObjectId) : Prop where
  left : Held r w a i
  right : Held r w b j
  same : a.payload.family = b.payload.family
  global : a.offset = 0 ∧ b.offset = 0

theorem Pair.flip (h : Pair r w a b i j) : Pair r w b a j i :=
  ⟨h.right,h.left,h.same.symm,h.global.symm⟩

theorem Pair.more (h : Pair r w a b i j) (e : w.extendsHeap t) : Pair r t a b i j :=
  ⟨h.left.more e,h.right.more e,h.same,h.global⟩

theorem Pair.sites (h : Pair r w a b i j) (since : Bool) : site a since = site b since := by
  unfold site
  rw [h.same]

def operand (r : Realm) (w : World S) (x : Point) (z : World S) :=
  ∃ id, Created r w x id z ∧ Held r z x id

def SettingsReadAfter (w : World S) (i : ObjectId) (hours : Bool) (m : Mode) (x : Text)
    (f : Family) :=
  let a := args hours m x
  ∃ steps, Options.readOrder .difference f = some steps ∧
    TemporalRound.Reads w i a .difference steps (Options.untilError .difference a.lookup steps)

structure Call (strict since hours : Bool) (m : Mode) (r : Realm) (a b : Point)
    (i j : ObjectId) (x : Text) (expected : List Literal) (w z : World S) : Prop where
  context : Pair r w a b i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a since).target
  callable : r.calls r.fn = true
  lookup : TemporalInvalid.MemberLookup r (site a since) w i
  invoke : ∃ opt t u d result,
    t = w.push ((args hours m x).bag r) none ∧ opt = w.heap.nodes.length ∧
    TemporalInvalid.Enters (site a since) t i [.object j,.object opt] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    operand r t b u ∧ w.heap.node opt = none ∧ t.internal opt = none ∧
    SettingsReadAfter u opt hours m x a.payload.family ∧
    Created r u ⟨.duration d,0⟩ result z ∧ z.internal result = some (.duration d) ∧
    Correct since hours m a b x expected d

theorem call {x xs} (strict : Bool) (live : Live r (site a since) w) (clean : Clean r w)
    (pair : Pair r w a b i j) (ok : test since hours m a b x xs = true) :
    ∃ z, Call strict since hours m r a b i j x xs w z ∧ w.extendsHeap z := by
  obtain ⟨d,good⟩ := correct ok
  have proto : (site a since).op.proto = true := by cases since <;> rfl
  have found := Ready.method (s := site a since) pair.left.ready live proto
  let opt := args hours m x
  let t := w.push (opt.bag r) none
  obtain ⟨fresh,node,blank,wt⟩ := World.push_state w (opt.bag r) none
  have entry := pair.more wt
  have enter := TemporalInvalid.enters (s := site a since) entry.left.ready
    [.object j,.object w.heap.nodes.length]
  have valid : b.payload.valid = true := by
    obtain ⟨_,stored,_,valid,_⟩ := entry.right.ready
    cases Option.some.inj (stored.symm.trans entry.right.slot)
    exact valid
  obtain ⟨o,u,copy,held,tu⟩ := TemporalRound.create r t valid
  have wu := World.append wt tu
  have seen := opt.visible (clean.preserved wu) (tu.2 _ _ node).1
  have trace := TemporalRound.accepted seen good.options
  obtain ⟨k,z,created,result,uz⟩ := TemporalRound.create r u (p := ⟨.duration d,0⟩) good.valid
  exact ⟨_,⟨pair,live.resolved strict,live.callable,found,_,_,u,d,k,rfl,rfl,enter,
    entry.left.slot,entry.right.slot,⟨o,copy,held⟩,fresh,blank,trace,created,result.slot,good⟩,
    World.append wu uz⟩

end JsProof.Test262.TemporalDelta
