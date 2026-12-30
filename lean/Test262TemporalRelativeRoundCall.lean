import Test262TemporalRelativeRoundOptions

/-!
A callback first rounds the original duration, then calls negated and
rounds the fresh object using the other date. Every observed result
has its own allocation and independently derived fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}
open TemporalPrecision (Pristine Bag)
open TemporalInvalid.Example (box)

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (w : World S) (m : Mode)
    (unit : Text) (d : Duration) (a : Date) (i j : ObjectId)
    (xs : List Literal) (z : World S) : Prop where
  resolved : Resolved strict w.heap r.root r.fn site.target
  lookup : TemporalInvalid.MemberLookup r site w i
  callable : r.calls r.fn = true
  invocation : ∃ id t output k, OptionsRead r fn m unit a j w id t ∧
    TemporalInvalid.Enters site t i [.object id] ∧ t.internal i = some (.duration d) ∧
    Correct m a d unit xs output ∧ Created r t (duration output) k z ∧
    z.internal k = some (.duration output)

theorem call (strict : Bool) (h : Home r fn g w)
    (base : Held r w (duration d) i) (anchor : Held r w (date a) j)
    (ok : test m a d unit xs = true) :
    ∃ z, Call strict r fn w m unit d a i j xs z ∧ w.extendsHeap z := by
  obtain ⟨output,valid⟩ := correct ok
  obtain ⟨id,t,reads,wt⟩ := options h anchor valid.options
  obtain ⟨k,z,created,result,tz⟩ := TemporalRound.create r t (p := duration output) valid.valid
  have entry := base.more wt
  exact ⟨z,⟨h.live.resolved strict,TemporalInvalid.Ready.method base.ready h.live rfl,
    h.live.callable,id,t,output,k,reads,TemporalInvalid.enters entry.ready _,
    entry.slot,valid,created,result.slot⟩,World.append wt tz⟩

structure Receivers (r : Realm) (w : World S) (d : Duration) (a b : Date) (i j l : ObjectId) : Prop where
  base : Held r w (duration d) i
  left : Held r w (date a) j
  right : Held r w (date b) l

theorem Receivers.keep (h : Receivers r w d a b i j l) (ext : w.extendsHeap z) :
    Receivers r z d a b i j l :=
  ⟨h.base.more ext,h.left.more ext,h.right.more ext⟩

def StepPair (strict : Bool) (m : Mode) (r : Realm) (fn g : ObjectId)
    (d : Duration) (a b : Date) (i j l : ObjectId) : TemporalInfinity.Step S Row :=
  fun x w z => ∃ t k v, Call strict r fn w m x.unit d a i j x.forward t ∧
    Negated strict r g t d i k v ∧
    Call strict r fn v m x.unit (negateDuration d) b k l x.backward z

theorem pair {x} (strict : Bool) (h : Home r fn g w) (recvs : Receivers r w d a b i j l)
    (valid : (negateDuration d).valid = true) (ok : both m a b d x = true) :
    ∃ z, StepPair strict m r fn g d a b i j l x w z ∧ w.extendsHeap z := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,left,wt⟩ := call strict h recvs.base recvs.left pos
  obtain ⟨k,v,invert,stored,tv⟩ := negate strict (h.keep wt) (recvs.base.more wt) valid
  have wv := World.append wt tv
  obtain ⟨z,right,vz⟩ := call strict (h.keep wv) stored (recvs.right.more wv) neg
  exact ⟨_,⟨t,k,v,left,invert,right⟩,World.append wv vz⟩

end JsProof.Test262.TemporalRelativeRound
