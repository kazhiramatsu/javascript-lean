import Test262TemporalSubsecondShiftLocals

/-!
The nested Duration.from gets all ten members. The single present field is an exact integer even for the larger local value. Omitted members contribute zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId} {f : Family}
  {sub strict : Bool} {x y : Payload} {d : Duration} {big : Nat} {a : Term} {e : Env} {q : Query} {p : Program}

def part : Scale → Part
  | .sec => .seconds
  | .milli => .milliseconds
  | .micro => .microseconds
  | .nano => .nanoseconds

def bag (a : Term) (big : Nat) : Bag := [(part a.scale,.int (a.number big))]

theorem content (a : Term) (big : Nat) : TemporalTypes.duration (bag a big) = a.raw big := by
  rcases a with ⟨k,amount⟩
  cases k <;> rfl

theorem present (a : Term) : part a.scale ∈ durationKeys := by
  cases a.scale <;> decide

inductive Source (e : Env) (w : World S) (big : Nat) : Amount → Prop where
  | safe {neg} : IntrinsicOwn.Reads w.heap e.number (key (name neg)) (safeValue neg) →
      Source e w big (.safe neg)
  | localValue {neg} : Resolution.Captured big big →
      Source e w big (.localValue neg)

theorem source (h : Context e f sub w) (huge : Resolution.Captured big big) (v : Amount) :
    Source e w big v := by
  cases v with
  | safe neg => exact .safe (HasSlot.read (h.numbers neg))
  | localValue => exact .localValue huge

structure ReadAll (w : World S) (j : ObjectId) (a : Term) (big : Nat) : Prop where
  order : ∀ k, k ∈ durationKeys → TemporalTypes.Seen w j k (TemporalTypes.lookup k (bag a big))
  present : part a.scale ∈ durationKeys
  coefficient : TemporalTypes.Seen w j (part a.scale) (some (.int (a.number big)))
  exact : (Literal.integer (a.number big)).Exact
  defaults : TemporalTypes.duration (bag a big) = a.raw big

theorem access (h : Context e f sub w) (stored : TemporalTypes.Stored e.base (bag a big) j w)
    (precise : Span a big sub) : ReadAll w j a big := by
  have read := stored.read h.clean
  have found := read (part a.scale)
  rw [bag,TemporalTypes.lookup,ite_eq_left rfl] at found
  exact ⟨fun k _ => read k,present a,found,exactInput precise,content a big⟩

structure Factory (strict : Bool) (e : Env) (w : World S) (a : Term) (big : Nat)
    (i : ObjectId) (t : World S) : Prop where
  resolves : Resolved strict w.heap e.base.root e.fromFn (.method "Duration" false "from")
  callable : e.base.calls e.fromFn = true
  src : Source e w big a.amount
  object : ∃ j u, TemporalTypes.Made e.base w (bag a big) j u ∧
    TemporalTypes.Stored e.base (bag a big) j u ∧ ReadAll u j a big ∧
    Make e.base u (.duration (a.raw big)) i t
  result : Stored e.base t i (.duration (a.raw big))

theorem factory (strict : Bool) (h : Context e f sub w) (huge : Resolution.Captured big big)
    (ok : Span a big sub) : ∃ i t, Factory strict e w a big i t ∧ w.extendsHeap t := by
  obtain ⟨j,u,make,stored,wu⟩ := TemporalTypes.made e.base w (bag a big)
  obtain ⟨i,t,made,out,ut⟩ := make_duration e.base u ok.argument.output
  exact ⟨i,t,⟨resolved _ (.method h.duration h.factory),h.calls,source h huge _,
    ⟨j,u,make,stored,access (h.keep wu) stored ok,made⟩,out⟩,World.append wu ut⟩

end JsProof.Test262.TemporalSubsecondShift
