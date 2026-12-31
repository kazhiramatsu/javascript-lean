import Test262TemporalShiftEdgeArgs

/-!
Preserve the first receiver and duration across the caught RangeError. In a mirrored assertion retrieve the second method before calling negated, then convert that returned object.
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

structure Invocation (strict : Bool) (e : Env) (sub reject : Bool) (d : Duration)
    (x : Receiver) (p : Local) (i j k : ObjectId) (w z : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap e.base.root (e.here sub).fn (target sub).target
  receiver : Held e.base w (point x p) i
  entered : TemporalInvalid.Enters (target sub) w i (Arguments j k reject)
  flow : ∃ u t, Operand e.base w j sub d u ∧ Policy e.base u k reject t ∧
    Failed p.civil reject (signed sub d) ∧ Caught (e.here sub) t z
  retained : Held e.base z (point x p) i
  ext : w.extendsHeap z

theorem invoke (s : Bool) (home : Home e l w) (held : Held e.base w (point x p) i)
    (arg : ∃ u, Operand e.base w j sub d u ∧ w.extendsHeap u)
    (opt : HasPolicy e.base w k reject) (bad : Failed p.civil reject (signed sub d)) :
    ∃ z, Invocation s e sub reject d x p i j k w z := by
  obtain ⟨u,operand,wu⟩ := arg
  obtain ⟨t,opt,ut⟩ := policy (opt.keep wu)
  have wt := World.append wu ut
  obtain ⟨z,caught,tz⟩ := TemporalInvalid.caught ((home.keep wt).live.dates.lookup sub)
  have wz := World.append wt tz
  exact ⟨_,(home.live.dates.lookup sub).resolved s,held,TemporalInvalid.enters held.ready _,
    ⟨_,_,operand,opt,bad,caught⟩,held.more wz,wz⟩

def Continue (s : Bool) (e : Env) (l : Handles) (sub : Bool) (d : Duration)
    (j : ObjectId) (w z : World S) : Option Binding → Prop
  | none => z = w
  | some b =>
    ∃ x p i u h t, SetUp s e l b w x p i u ∧ Lookup e sub u i ∧
      TemporalMonthOverflow.Negated s e l.negated d u j h t ∧
      Invocation s e sub false (negateDuration d) x p i h 0 t z ∧
      Stored e.base z j d

theorem follow (s : Bool) (home : Home e l w)
    (slot : Slot e.base w j (some a.amount)) (ok : Material sub a.amount d)
    {other : Option Binding} (more : More sub d a other) :
    ∃ z, Continue s e l sub d j w z other ∧ w.extendsHeap z := by
  cases more with
  | stop => exact ⟨_,rfl,World.unchanged _⟩
  | another valid check2 =>
    obtain ⟨x,p,i,u,setup,bad⟩ := setUp s home check2
    have live := home.keep setup.ext
    have old := (durationSlot slot ok).keep setup.ext
    obtain ⟨h,t,neg⟩ := TemporalMonthOverflow.negate s live.live old valid
    have policy : HasPolicy e.base t 0 false := fun h => by cases h
    obtain ⟨z,run⟩ := invoke s (live.keep neg.ext) (setup.saved.more neg.ext)
      (reversed neg.result bad.valid) policy bad
    exact ⟨_,⟨x,p,i,u,h,t,setup,lookup live setup.saved sub,neg,run,neg.kept.keep run.ext⟩,
      World.append setup.ext (World.append neg.ext run.ext)⟩

end JsProof.Test262.TemporalShiftEdge
