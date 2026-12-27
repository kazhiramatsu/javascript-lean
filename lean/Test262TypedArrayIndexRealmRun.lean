import Test262TypedArrayIndexRealmPlan

/-! A single host intervention per direct constructor iteration.
The lookup and detachment are over the same foreign view. The
invoking intrinsic supplies the error realm. Every subsequent
operation either preserves both the backing state and ordinary
heap, or throws the expected, immediately caught TypeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndexRealm
open Objects TypedArrays
open TypedArrayIndex (Snapshot Prepared Classified)
open TypedArrayFamily (Visits)
open TypedArrayWrite (isBig scalar)

def Operation.check (p : Program) : Operation → Bool
  | .probe q => q.check p.off
  | .delete key expected => numeric key && expected
  | .put key v => numeric key && coerces p.big v
  | .define owner expected before after =>
    available p before && numeric after && decide (owner = expected)

inductive Answer (live a : Snapshot) : Operation → Prop where
  | probe : TypedArrayIndex.Answers a q → Answer live a (.probe q)
  | delete : Classified key (.numeric n) →
      (∀ h : TypedArrayOrdinary.Store, TypedArrayDelete.Removal a h key true h) →
      Answer live a (.delete key true)
  | put : Classified key (.numeric n) →
      scalar (isBig a.record.view.element) v = some (.normal x) →
      Stored a key v → Answer live a (.put key v)
  | define : Captured live before d → Classified after (.numeric n) →
      Refused a owner expected after d → Answer live a (.define owner expected before after)

variable {p : Program} {k : Element} {little : Bool} {mem : DataViews.Bytes}

theorem kind_match (single : p.family ≠ .all) (allowed : p.family.contains k = true) :
    p.big = isBig k := by
  rw [Program.big]
  cases e : p.family with
  | all => exact False.elim (single e)
  | numeric | big => rw [e] at allowed;cases k <;> first | rfl | cases allowed

theorem answer_iff {op : Operation} (ready : Prepared p.off k .passthrough little mem)
    (big : p.big = isBig k) :
    op.check p = true ↔ Answer (p.live.snapshot k .passthrough little mem)
      (p.off.snapshot k .passthrough little mem) op := by
  have off : (p.off.snapshot k .passthrough little mem).record.capacity = .detached := rfl
  cases op with
  | probe q =>
    rw [Operation.check,TypedArrayIndex.answers_iff ready]
    constructor
    · exact Answer.probe
    · intro proof;cases proof with | probe h => exact h
  | delete key expected =>
    rw [Operation.check,Bool.and_eq_true,numeric_iff]
    constructor
    · rintro ⟨⟨n,tag⟩,rfl⟩
      exact .delete tag (TypedArrayDelete.detached tag off)
    · intro proof;cases proof with | delete tag _ => exact ⟨⟨_,tag⟩,rfl⟩
  | put key v =>
    rw [Operation.check,Bool.and_eq_true,numeric_iff,big,coerces_iff]
    constructor
    · rintro ⟨⟨n,tag⟩,⟨x,cast⟩⟩
      exact .put tag cast (stored off tag cast)
    · intro proof;cases proof with | put tag cast _ => exact ⟨⟨_,tag⟩,⟨_,cast⟩⟩
  | define owner expected before after =>
    rw [Operation.check,Bool.and_eq_true,Bool.and_eq_true,captured_iff ready,numeric_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨d,hit⟩,⟨n,tag⟩⟩,rfl⟩
      exact .define hit tag (refused off tag owner d)
    · intro proof
      cases proof with
      | define hit tag caught => exact ⟨⟨⟨_,hit⟩,⟨_,tag⟩⟩,wrong_origin caught⟩

inductive Observations (live a : Snapshot) : List Operation → Prop where
  | nil : Observations live a []
  | next : Answer live a op → Observations live a rest → Observations live a (op :: rest)

theorem observations_iff {ops : List Operation}
    (ready : Prepared p.off k .passthrough little mem) (big : p.big = isBig k) :
    ops.all (Operation.check p) = true ↔ Observations (p.live.snapshot k .passthrough little mem)
      (p.off.snapshot k .passthrough little mem) ops := by
  induction ops with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons op rest ih =>
    rw [List.all_cons,Bool.and_eq_true,answer_iff ready big,ih]
    constructor
    · exact fun h => .next h.1 h.2
    · intro proof;cases proof with | next front back => exact ⟨front,back⟩

structure Foreign (p : Program) (k : Element) : Prop where
  bound : Bound k
  step : TypedArraySetup.Detached (p.live.request.layout k .passthrough) (p.live.request.capacity k)
  separate : Identity.mk .other (p.live.record k .passthrough).view.buffer ≠
    Identity.mk .caller TypedArrayStates.bufferId

theorem foreign_step (ready : Prepared p.off k .passthrough little mem) : Foreign p k :=
  ⟨bound k,ready.host rfl,(bound k).backing⟩

def Iteration (p : Program) (little : Bool) (k : Element) :=
  Foreign p k ∧ ∃ mem, Prepared p.off k .passthrough little mem ∧
    Observations (p.live.snapshot k .passthrough little mem)
      (p.off.snapshot k .passthrough little mem) p.actions

structure Verified (p : Program) : Prop where
  single : p.family ≠ .all
  ready : p.off.check = true
  visits : ∀ half little : Bool, Visits (Iteration p little) (p.family.elements half)

def check (p : Program) :=
  decide (p.family ≠ .all) && p.off.check && p.actions.all (Operation.check p)

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨single,ok⟩,observed⟩
    refine ⟨single,ok,?_⟩
    intro half little
    apply TypedArrayFamily.visits_iff.mpr
    intro k member
    obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared ok member (TypedArrayIndex.first_factory p.off) little
    exact ⟨foreign_step ready,mem,ready,(observations_iff ready (kind_match single (((p.family.admitted k half).mp member).1))).mp observed⟩
  · intro ok
    obtain ⟨k,member,_,mem,ready,trace⟩ := TypedArrayFamily.visits_nonempty (ok.visits true false)
    exact ⟨⟨ok.single,ok.ready⟩,(observations_iff ready (kind_match ok.single member)).mpr trace⟩

end JsProof.Test262.TypedArrayIndexRealm
