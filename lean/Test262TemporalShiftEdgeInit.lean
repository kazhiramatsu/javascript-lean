import Test262TemporalShiftEdgeProject

/-!
Initialize the receiver, perform Get for the selected method and retain its original slot. Options are evaluated before entry and read only after duration conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Ready)
open TemporalShiftError (Env site)
open TemporalStringPrecision (Bound bound)
variable {S : Type} {w u t z m : World S} {e : Env} {r : Realm} {b b' : Binding}
  {i j k h n fn : ObjectId} {a : Args} {d : Duration} {strict sub : Bool}
  {x : Receiver} {p : Local} {src : Origin} {q : Program}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalMonthOverflow (Stored)
open TemporalTypes (Clean)
variable {l : Handles} {f : Family} {v : Input} {y : Payload} {ns : Int} {reject : Bool}
open TemporalDefault (Allocated Slot Material Converted)
open TemporalMonthOverflow (Defaults omitted)
open TemporalInvalid (MemberLookup Caught)
variable {amt : Amount}

structure SetUp (strict : Bool) (e : Env) (l : Handles) (b : Binding)
    (w : World S) (x : Receiver) (p : Local) (i : ObjectId) (t : World S) : Prop where
  value : ValueOf b.source x
  seen : Located x p
  object : ∃ m, Prepare strict e l w m x b.source ∧ Created e.base m (point x p) i t
  bound : Assigned strict b x i
  saved : Held e.base t (point x p) i
  ext : w.extendsHeap t

theorem setUp (s : Bool) (home : Home e l w) (ok : Checked b reject d) :
    ∃ x p i t, SetUp s e l b w x p i t ∧ Failed p.civil reject d := by
  obtain ⟨x,p,v,pos,bad⟩ := ok.proof
  obtain ⟨m,source,wm⟩ := prepare s home v
  obtain ⟨i,t,made,held,mt⟩ := TemporalRound.create e.base m (pointValid pos)
  exact ⟨_,_,_,_,⟨v,pos,⟨_,source,made⟩,assigned _ _ _ _,held,World.append wm mt⟩,bad⟩

def target (sub : Bool) := site .zonedDateTime sub

def Lookup (e : Env) (sub : Bool) (w : World S) (i : ObjectId) :=
  MemberLookup (e.here sub) (target sub) w i

theorem lookup (h : Home e l w) (held : Held e.base w (point x p) i) (sub : Bool) :
    Lookup e sub w i := by
  have ready : Ready (e.here sub) w (target sub).family i := held.ready
  have member : (target sub).op.proto = true := by cases sub <;> rfl
  exact ready.method (h.live.dates.lookup sub) member

def rejectObject (r : Realm) :=
  TemporalBrand.record r.toRealm "overflow" (.text (ascii "reject")) none

def HasPolicy (r : Realm) (w : World S) (k : ObjectId) (reject : Bool) :=
  reject = true → w.heap.node k = some (rejectObject r) ∧ w.internal k = none

theorem HasPolicy.keep (h : HasPolicy r w k reject) (ext : w.extendsHeap t) :
    HasPolicy r t k reject := by
  intro yes
  obtain ⟨node,slot⟩ := h yes
  exact ⟨(ext.2 _ _ node).1,(ext.2 _ _ node).2.trans slot⟩

def OptionsCreated (r : Realm) (w : World S) (k : ObjectId) (reject : Bool) (t : World S) :=
  if reject then t = w.push (rejectObject r) none ∧ w.heap.node k = none else t = w

theorem options (r : Realm) (w : World S) (reject : Bool) :
    ∃ k t, OptionsCreated r w k reject t ∧ HasPolicy r t k reject ∧ w.extendsHeap t := by
  cases reject with
  | false => exact ⟨0,_,rfl,(fun h => by cases h),World.unchanged _⟩
  | true =>
    obtain ⟨fresh,node,slot,ext⟩ := World.push_state w (rejectObject r) none
    exact ⟨_,_,⟨rfl,fresh⟩,fun _ => ⟨node,slot⟩,ext⟩

def Arguments (j k : ObjectId) (reject : Bool) : List V :=
  if reject then [.object j,.object k] else [.object j]

inductive Policy (r : Realm) (w : World S) (k : ObjectId) : Bool → World S → Prop where
  | default {t : World S} : Defaults w t → Policy r w k false t
  | reject : Options.parameter .optional (.object k) = .normal (.object k) →
      IntrinsicOwn.Reads w.heap k (key "overflow") (.primitive (.text (ascii "reject"))) →
      Constrain.overflow (.primitive (.text (ascii "reject"))) = some (ascii "reject") →
      Policy r w k true w

theorem policy (ok : HasPolicy r w k reject) :
    ∃ t, Policy r w k reject t ∧ w.extendsHeap t := by
  cases reject with
  | false =>
    obtain ⟨_,created,ext⟩ := omitted w
    exact ⟨_,.default created,ext⟩
  | true =>
    exact ⟨_,.reject rfl (IntrinsicOwn.reads (w := true) (e := true) (c := true)
      (ok rfl).1 (Object.own_put _ _ _)) rfl,World.unchanged _⟩

end JsProof.Test262.TemporalShiftEdge
