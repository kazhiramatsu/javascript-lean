import Test262TemporalSlotBind

/-!
Require a protected argument, match the family before dispatch,
and use the method on the constructed receiver in the completed
argument heap. A from result must have a fresh slot of its own.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type}

structure Program where
  site : Site
  args : List Arg
  assertion : Option Text
  deriving Lean.ToExpr, Repr

def fits (s : Site) : Arg → Bool
  | .constructed a => decide (a.family = s.family)
  | .bag f _ => decide (f = s.family ∧ f ≠ .duration)
  | .relative op _ => decide (s.family = .duration ∧ s.op = op)

def supplied : Arg → Bool
  | .constructed _ => false
  | _ => true

def receiver (s : Site) : List Arg → Bool
  | .constructed a::_ => decide (a.family = s.family)
  | _ => !s.op.proto

def Answer.allowed : Answer → Option Text → Bool
  | .instance p,expected => p.valid && match expected with
    | none => true
    | some id => decide (calendar p = some id)
  | _,expected => expected.isNone

def check (p : Program) :=
  p.site.target.admitted && p.args.all (fits p.site) && p.args.any supplied &&
  receiver p.site p.args && (values p.args).any fun args =>
    (compute p.site.op args).any (·.allowed p.assertion)

def Enter (r : Realm) (s : Site) (w : World S) (js : List ObjectId) : Prop :=
  s.op.proto = true → ∃ k rest, js = k::rest ∧ TemporalInvalid.MemberLookup r s w k ∧
    TemporalInvalid.Enters s w k (rest.map Objects.Value.object)

theorem entry {r : Realm} {s : Site} {w : World S} {i es js xs}
    (ready : Ready r w i es js xs) (live : Live r s w)
    (ok : receiver s es = true) : Enter r s w js := by
  intro member
  cases ready with
  | nil => change (!s.op.proto) = true at ok; rw [member] at ok; cases ok
  | @cons a k x rest tail vs first _ =>
    cases a with
    | bag | relative => change (!s.op.proto) = true at ok; rw [member] at ok; cases ok
    | constructed arg =>
      rw [receiver] at ok
      cases first with
      | constructed good held =>
        have eq := good.2.2.1.trans (of_decide_eq_true ok)
        have recvr : TemporalInvalid.Ready r w s.family k := by
          rw [← eq]
          exact held.ready
        exact ⟨_,_,rfl,recvr.method live member,TemporalInvalid.enters recvr _⟩

inductive Returned (r : Realm) (w : World S) :
    Answer → Option Text → World S → Prop where
  | number : Returned r w (.sign n) none w
  | seconds : Returned r w (.seconds n) none w
  | boolean : Returned r w (.flag v) none w
  | made {t : World S} : Created r w ⟨p,0⟩ i t → Held r t ⟨p,0⟩ i →
      (∀ id, expected = some id → lookup t i = some id) →
      Returned r w (.instance p) expected t

theorem finishCall {y : Answer} {expected} (r : Realm) (w : World S)
    (ok : y.allowed expected = true) :
    ∃ t, Returned r w y expected t ∧ w.extendsHeap t := by
  cases y with
  | sign => cases expected with
    | some => cases ok
    | none => exact ⟨_,.number,World.unchanged _⟩
  | seconds => cases expected with
    | some => cases ok
    | none => exact ⟨_,.seconds,World.unchanged _⟩
  | flag => cases expected with
    | some => cases ok
    | none => exact ⟨_,.boolean,World.unchanged _⟩
  | «instance» p =>
    obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,t,c,h,e⟩ := TemporalRound.create r w (p := ⟨p,0⟩) valid
    refine ⟨_,.made c h ?_,e⟩
    intro id hit
    subst expected
    rw [lookup,h.slot]
    exact of_decide_eq_true more

end JsProof.Test262.TemporalSlot
