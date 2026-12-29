import Test262TemporalPrecisionObserve

/-!
Use the actual receiver and operand slots. Literal and arrow options
are evaluated before the call. With omitted or undefined options,
GetOptionsObject allocates a new null-prototype object only after the
other Temporal value has been copied. The result is a fresh Duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)
open TemporalDelta (Pair site operand)
variable {S : Type} {r : Realm} {w t v u z : World S} {i j fn id : ObjectId}
  {a b : Point} {q : Query} {bag : Bag} {strict : Bool}

def Before (r : Realm) (fn : ObjectId) (bag : Bag) (w : World S) (id : ObjectId) (t : World S) :=
  if bag.supplied then w.heap.node id = none ∧ id = w.heap.nodes.length ∧
    t = w.push (bag.object r fn) none else t = w

def After (r : Realm) (fn : ObjectId) (bag : Bag) (u : World S) (id : ObjectId) (v : World S) :=
  if bag.supplied then v = u else u.heap.node id = none ∧ id = u.heap.nodes.length ∧
    v = u.push (bag.object r fn) none

structure Setup (r : Realm) (fn : ObjectId) (bag : Bag) (w : World S) (b : Point)
    (id : ObjectId) (t u v : World S) : Prop where
  supplied : Before r fn bag w id t
  copied : operand r t b u
  defaults : After r fn bag u id v
  options : v.heap.node id = some (bag.object r fn)
  slot : v.internal id = none
  before : w.extendsHeap t
  after : t.extendsHeap v

theorem prepare (r : Realm) (fn : ObjectId) (bag : Bag) (w : World S)
    (valid : b.payload.valid = true) :
    ∃ i t u v, Setup r fn bag w b i t u v := by
  let o := bag.object r fn
  cases style : bag.supplied with
  | true =>
    obtain ⟨fresh,node,blank,wt⟩ := World.push_state w o none
    obtain ⟨j,u,made,held,tu⟩ := TemporalRound.create r (w.push o none) valid
    have more := tu.2 _ _ node
    refine ⟨_,_,_,_,?_,⟨_,made,held⟩,?_,more.1,more.2.trans blank,wt,tu⟩
    · rw [Before,style,ite_eq_left rfl]; exact ⟨fresh,rfl,rfl⟩
    · rw [After,style,ite_eq_left rfl]
  | false =>
    obtain ⟨j,u,made,held,wu⟩ := TemporalRound.create r w valid
    obtain ⟨fresh,node,blank,uv⟩ := World.push_state u o none
    refine ⟨_,_,_,_,?_,⟨_,made,held⟩,?_,node,blank,World.unchanged _,World.append wu uv⟩
    · rw [Before,style]; rfl
    · rw [After,style]; exact ⟨fresh,rfl,rfl⟩

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point)
    (i j : ObjectId) (q : Query) (w z : World S) : Prop where
  held : Pair r w a b i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a q.since).target
  callable : r.calls r.fn = true
  lookup : TemporalInvalid.MemberLookup r (site a q.since) w i
  invoke : ∃ opt t u v s d result,
    Setup r fn q.bag w b opt t u v ∧
    TemporalInvalid.Enters (site a q.since) t i (q.bag.arguments j opt) ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    ReadOptions v opt q.bag a.payload.family s ∧
    Created r v ⟨.duration d,0⟩ result z ∧ z.internal result = some (.duration d) ∧
    Correct q a b d s

theorem call (strict : Bool) (live : Live r (site a q.since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (ok : test q a b = true) : ∃ z, Call strict r fn a b i j q w z ∧ w.extendsHeap z := by
  obtain ⟨d,s,good⟩ := correct ok
  have member : (site a q.since).op.proto = true := by
    cases h : q.since <;> rfl
  have found := TemporalInvalid.Ready.method (s := site a q.since) pair.left.ready live member
  have valid : b.payload.valid = true := by
    obtain ⟨_,stored,_,valid,_⟩ := pair.right.ready
    cases Option.some.inj (stored.symm.trans pair.right.slot)
    exact valid
  obtain ⟨id,t,u,v,setup⟩ := prepare r fn q.bag w valid
  have entry := pair.more setup.before
  have enter := TemporalInvalid.enters (s := site a q.since) entry.left.ready
    (q.bag.arguments j id)
  have wv := World.append setup.before setup.after
  have reads := read_options (clean.more wv) setup.options good.settings
  obtain ⟨k,z,created,result,vz⟩ := TemporalRound.create r v (p := ⟨.duration d,0⟩) good.valid
  exact ⟨_,⟨pair,live.resolved strict,live.callable,found,id,t,u,v,s,d,k,
    setup,enter,entry.left.slot,entry.right.slot,reads,created,result.slot,good⟩,
    World.append wv vz⟩

end JsProof.Test262.TemporalPrecision
