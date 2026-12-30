import Test262TemporalShiftEdgeRealm

/-!
The conversion receiver exists in the same heap as the instant. Resolve toZonedDateTime through its actual prototype, check the brand and supply the single UTC argument.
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

def zoneArg : V := .primitive (.text ISO.utcId)

structure Projected (strict : Bool) (e : Env) (l : Handles) (v : Input)
    (w : World S) (ns : Int) (t : World S) : Prop where
  ctor : TemporalBuiltin.Resolved strict w.heap e.base.root (l.ctor v.family) (.ctor v.family.name)
  calls : e.base.calls (l.ctor v.family) = true ∧ e.base.calls (l.method v.family) = true
  path : TemporalBuiltin.Resolved strict t.heap e.base.root (l.method v.family)
    (.method v.family.name true "toZonedDateTime")
  object : ∃ i data, TemporalInvalid.New e.base w v i t ∧
    v.evaluate = some data ∧ t.internal i = some data ∧ ofPlain data = some ns ∧
    (∀ call, Get call t.heap i (key "toZonedDateTime") (.object i) 2
      (.normal (.object (l.method v.family)),t.heap)) ∧
    ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      Objects.Temporal.enter t.slots (.require v.family) (.object i) [zoneArg] t.heap next =
        next i [zoneArg] t.heap

theorem project (s : Bool) (home : Home e l w) (ok : v.evaluate = some y)
    (hit : ofPlain y = some ns) : ∃ t, Projected s e l v w ns t ∧ w.extendsHeap t := by
  have proj : Projection e l v.family w := by
    rw [← (TemporalConstruct.valid ok).2.2.1]
    cases y <;> try solve | cases hit
    · exact home.date
    · exact home.dateTime
  obtain ⟨i,t,built,held,ext⟩ := TemporalShiftError.make e w ok
  have live := proj.keep ext
  refine ⟨_,⟨TemporalBuiltin.resolved s (.ctor proj.ctor),proj.calls,TemporalBuiltin.resolved s
    (.member live.ctor live.prototype live.method),i,y,built,ok,held.stored _ ok,hit,?_,
    accepted held.ready.branded _ _⟩,ext⟩
  obtain ⟨_,_,_,_,node⟩ := held.ready
  obtain ⟨_,proto,slot⟩ := live.method
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own proto slot),Objects.Read.data⟩

def Prepare (s : Bool) (e : Env) (l : Handles) (w t : World S) (x : Receiver) : Origin → Prop
  | .direct _ _ | .alias _ _ =>
    TemporalBuiltin.Resolved s w.heap e.base.root e.base.ctor (.ctor "ZonedDateTime") ∧
      e.base.calls e.base.ctor = true ∧ t = w
  | .fromText _ =>
    TemporalBuiltin.Resolved s w.heap e.base.root l.fromString (.method "ZonedDateTime" false "from") ∧
      e.base.calls l.fromString = true ∧ t = w
  | .convert v => Projected s e l v w x.epoch t

theorem prepare (s : Bool) (home : Home e l w) (ok : ValueOf src x) :
    ∃ t, Prepare s e l w t x src ∧ w.extendsHeap t := by
  have env := home.live.dates
  cases ok with
  | direct | alias => exact ⟨_,⟨env.receiver s,env.callable.1,rfl⟩,World.unchanged _⟩
  | fromText =>
    exact ⟨_,⟨TemporalBuiltin.resolved s (.method (env.lookup false).first home.fromString),
      home.callable,rfl⟩,World.unchanged _⟩
  | convert ok hit => exact project s home ok hit

def Assigned (s : Bool) (b : Binding) (x : Receiver) (i : ObjectId) :=
  match b.source with
  | .alias max _ =>
    TemporalDayEdge.Declared s "nsMaxInstant" (.primitive (.big max.value)) ∧
    TemporalDayEdge.Declared s "nsMinInstant" (.primitive (.big (-max.value))) ∧
    TemporalDayEdge.Declared s "epochNs" (.primitive (.big x.epoch)) ∧
    TemporalDayEdge.Declared s b.name (.object i)
  | _ => Bound s b.name (.object i)

theorem assigned (s : Bool) (b : Binding) (x : Receiver) (i : ObjectId) : Assigned s b x i := by
  rw [Assigned]
  cases b.source <;> try exact bound _ _ _
  exact ⟨TemporalDayEdge.declared _ _ _,TemporalDayEdge.declared _ _ _,
    TemporalDayEdge.declared _ _ _,TemporalDayEdge.declared _ _ _⟩

end JsProof.Test262.TemporalShiftEdge
