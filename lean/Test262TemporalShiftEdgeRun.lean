import Test262TemporalShiftEdgeInvoke

/-!
Execute both assertions in a shared world. In addition to the general result for arbitrary matching realms, provide a concrete witness for all required intrinsic slots.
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

def Executed (strict : Bool) (e : Env) (l : Handles) (q : Program) (w z : World S) :=
  ∃ x p i u j k t d m,
    SetUp strict e l q.first w x p i u ∧ Supplied strict e q.args q.sub u i j k t ∧
    Material q.sub q.args.amount d ∧
    Invocation strict e q.sub q.args.rejects d x p i j k t m ∧
    Continue strict e l q.sub d j m z q.again ∧
    Held e.base z (point x p) i ∧ Slot e.base z j (some q.args.amount) ∧ w.extendsHeap z

def Verified (s : Bool) (q : Program) :=
  (target q.sub).target.Listed ∧
  (TemporalBuiltin.Target.method "Duration" true "negated").Listed ∧
  (TemporalBuiltin.Target.method "PlainDate" true "toZonedDateTime").Listed ∧
  (TemporalBuiltin.Target.method "PlainDateTime" true "toZonedDateTime").Listed ∧
  (TemporalBuiltin.Target.method "ZonedDateTime" false "from").Listed ∧
  ∀ {S : Type} {e l} {w : World S}, Home e l w → ∃ z, Executed s e l q w z

theorem verified (ok : check q = true) (s : Bool) : Verified s q := by
  obtain ⟨d,plan⟩ := planned ok
  refine ⟨TemporalBuiltin.listed ?_,TemporalBuiltin.listed (by decide),
    TemporalBuiltin.listed (by decide),TemporalBuiltin.listed (by decide),
    TemporalBuiltin.listed (by decide),?_⟩
  · cases q.sub <;> decide
  intro S e l w home
  obtain ⟨x,p,i,u,start,bad⟩ := setUp s home plan.first
  obtain ⟨j,k,t,given⟩ := supply s (home.keep start.ext) start.saved q.sub plan.present
  have wt := World.append start.ext given.ext
  have next := home.keep wt
  obtain ⟨m,call⟩ := invoke s next (start.saved.more given.ext)
    (argument next given.duration plan.amount) given.option bad
  have kept := TemporalDefault.Slot.later given.duration call.ext
  obtain ⟨z,last,mz⟩ := follow s (next.keep call.ext) kept plan.amount plan.rest
  exact ⟨_,x,p,i,u,j,k,t,d,m,start,given,plan.amount,call,last,call.retained.more mz,
    TemporalDefault.Slot.later kept mz,World.append wt (World.append call.ext mz)⟩

theorem realized (ok : Verified strict q) : ∃ z, Executed strict initial hooks q world z :=
  ok.2.2.2.2.2 possible

end JsProof.Test262.TemporalShiftEdge
