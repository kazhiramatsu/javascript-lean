import Test262TemporalSubsecondShiftArgument

/-!
Read the receiver method, evaluate the argument, check the receiver brand, copy the freshly created argument, then negate on subtraction.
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

inductive Sign (r : Realm) (d b : Duration) (w : World S) : Bool → World S → Prop where
  | keep : b = d → Sign r d b w false w
  | flip {j : ObjectId} {t : World S} : b = TemporalTypes.negateDuration d → Make r w (.duration b) j t →
      Sign r d b w true t

theorem sign (r : Realm) (w : World S) (ok : Span a big sub) :
    ∃ t, Sign r (a.raw big) (a.signed big sub) w sub t ∧ w.extendsHeap t := by
  cases sub with
  | false => exact ⟨_,.keep rfl,World.unchanged _⟩
  | true =>
    obtain ⟨_,t,made,_,ext⟩ := make_duration r w ok.signed.output
    have eq : a.signed big true = TemporalTypes.negateDuration (a.raw big) := by
      rcases a with ⟨k,amount⟩
      cases k <;> rfl
    exact ⟨t,.flip eq made,ext⟩

/-- The first Duration object is the return from the nested factory.
    ToTemporalDuration takes the internal slot branch and allocates a copy
    before optional subtraction. -/
structure Invoke (strict : Bool) (e : Env) (f : Family) (sub : Bool) (i : ObjectId)
    (x : Payload) (a : Term) (big : Nat) (w t : World S) : Prop where
  receiver : Stored e.base w i x
  family : x.family = f
  target : (site f sub).target.Listed
  resolves : Resolved strict w.heap e.base.root e.base.fn (site f sub).target
  callable : e.base.calls e.base.fn = true
  method : TemporalInvalid.MemberLookup e.base (site f sub) w i
  duration : Span a big sub
  argument : ∃ j u k v, Factory strict e w a big j u ∧
    TemporalInvalid.Enters (site f sub) u i [.object j] ∧
    u.internal j = some (.duration (a.raw big)) ∧
    Make e.base u (.duration (a.raw big)) k v ∧ k ≠ j ∧
    Sign e.base (a.raw big) (a.signed big sub) v sub t

theorem invoke (strict : Bool) (h : Context e f sub w) (which : allowed f = true)
    (bigExact : Resolution.Captured big big) (held : Stored e.base w i x)
    (fam : x.family = f) (ok : Span a big sub) :
    ∃ t, Invoke strict e f sub i x a big w t ∧ w.extendsHeap t := by
  have ready : TemporalInvalid.Ready e.base w (site f sub).family i := fam ▸ held.ready
  obtain ⟨j,u,made,wu⟩ := factory strict h bigExact ok
  obtain ⟨k,v,copy,_,uv⟩ := make_duration e.base u ok.argument.output
  obtain ⟨t,neg,vt⟩ := sign e.base v ok
  have distinct : k ≠ j := by
    intro eq
    have missing := copy.created.2.1
    rw [eq,made.result.node] at missing
    cases missing
  have live := h.main.live
  exact ⟨t,⟨held,fam,known which sub,live.resolved strict,live.callable,
    ready.method live (by cases sub <;> rfl),ok,
    ⟨j,u,k,v,made,TemporalInvalid.enters (ready.preserved wu) _,made.result.slot,
      copy,distinct,neg⟩⟩,World.append wu (World.append uv vt)⟩

end JsProof.Test262.TemporalSubsecondShift
