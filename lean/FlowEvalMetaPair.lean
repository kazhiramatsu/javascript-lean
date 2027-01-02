import FlowEvalMetaCalls

/-!
Two positive scripts with separate VM invocations. The second call
starts in the heap left by the first. Prototype replacement first
allocates a new parent and checks for cycles. The original receiver still
has its own null data property. The natural-number check on the expected
literal preserves the existing profile's exact syntax restriction in
addition to checking the actual value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}
open EvalMeta (Attempt Handler fault delivered reset Blocked)
variable {a other : Attempt}
open EvalMeta (methodSite afterCall allocated parent another retarget)
variable {n expected : Nat}


open AnnexEvalComposition (unique)

theorem required {A : Type} {p : Prop} [Decidable p] {x : Code Heap A} {a : A} :
    Trace (require p x) h a t ↔ p ∧ Trace x h a t :=
  Flow.VM.execution_iff.trans (require_iff.trans (and_congr Iff.rfl Flow.VM.execution_iff.symm))

def observed (expected : V) : Code Heap Unit :=
  .read fun h => require (h.extra.assigned = expected) (.done ())

theorem observed_iff : Trace (observed v) h () t ↔ h.extra.assigned = v ∧ h = t := by
  rw [observed,reading,required,done_iff,and_iff_right rfl]

def targetPair (caller : Bool) (text : Text) : Code Heap Unit :=
  require (inner text = some .target) <|
   (ordinaryCall caller text .undef).bind fun
    | .normal _ => (observed .undef).bind fun _ =>
      (construct caller text).bind fun
        | .normal _ => observed (.object targetId)
        | _ => .blocked "construction failed"
    | _ => .blocked "ordinary call failed"

theorem target_steps (parsed : inner text = some .target) (caller : Bool) :
    Trace (ordinaryCall caller text .undef) initial (.normal .undef) afterCall ∧
    Trace (construct caller text) afterCall (.normal (.object allocated.1))
      (save allocated.2 (.object targetId)) ∧
    afterCall.extra.assigned = .undef ∧ allocated.1 ≠ targetId ∧
    afterCall.node allocated.1 = none ∧ allocated.2.node allocated.1 = some {prototype := some 5} := by
  obtain ⟨first,second,rest⟩ := EvalMeta.target_pair parsed caller
  exact ⟨trace_iff.mpr ((ordinaryCall_eq ..).trans first),
    trace_iff.mpr ((construct_eq ..).trans second),rest⟩

theorem target_ready (parsed : inner text = some .target) (caller : Bool) :
    Trace (targetPair caller text) initial () (save allocated.2 (.object targetId)) := by
  obtain ⟨first,second,saved,_⟩ := target_steps parsed caller
  rw [targetPair,required]
  exact ⟨parsed,bind_iff.mpr ⟨_,_,first,then_iff.mpr ⟨_,observed_iff.mpr ⟨saved,rfl⟩,
    bind_iff.mpr ⟨_,_,second,observed_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

theorem target_iff : Trace (targetPair caller text) initial () t ↔
    inner text = some .target ∧ t = save allocated.2 (.object targetId) := by
  constructor
  · intro hit
    have parsed := (required.mp hit).1
    exact ⟨parsed,(unique hit (target_ready parsed caller)).2⟩
  · rintro ⟨parsed,rfl⟩;exact target_ready parsed caller

def superPair (caller : Bool) (text : Text) (n expected : Nat) : Code Heap Unit :=
  require (inner text = some (.property (ascii "test262"))) <|
    (methodCall caller text).bind fun _ => (observed .undef).bind fun _ =>
     (reparent n).bind fun _ =>
      (methodCall caller text).bind fun _ =>
       (observed (num expected)).bind fun _ => require (n = expected) (.done ())

theorem super_steps (parsed : inner text = some (.property (ascii "test262")))
    (caller : Bool) (n : Nat) :
    Trace (methodCall caller text) initial () afterCall ∧
    Trace (reparent n) afterCall () (retarget n) ∧
    Trace (methodCall caller text) (retarget n) () (save (retarget n) (num n)) ∧
    home.own (key "test262") = some (.fresh (.primitive .null)) := by
  obtain ⟨first,_,second,rest⟩ := EvalMeta.super_pair parsed caller n
  exact ⟨store_trace.mpr ((methodCall_eq ..).trans first),(changed n).1,
    store_trace.mpr ((methodCall_eq ..).trans second),rest⟩

theorem super_ready (parsed : inner text = some (.property (ascii "test262")))
    (caller : Bool) (n : Nat) :
    Trace (superPair caller text n n) initial () (save (retarget n) (num n)) := by
  obtain ⟨first,link,second,_⟩ := super_steps parsed caller n
  rw [superPair,required]
  exact ⟨parsed,then_iff.mpr ⟨_,first,then_iff.mpr ⟨_,observed_iff.mpr ⟨rfl,rfl⟩,
    then_iff.mpr ⟨_,link,then_iff.mpr ⟨_,second,then_iff.mpr ⟨_,observed_iff.mpr ⟨rfl,rfl⟩,
      required.mpr ⟨rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩⟩⟩⟩

theorem super_iff : Trace (superPair caller text n expected) initial () t ↔
    inner text = some (.property (ascii "test262")) ∧ n = expected ∧
      t = save (retarget n) (num n) := by
  constructor
  · intro hit
    obtain ⟨parsed,steps⟩ := required.mp hit
    obtain ⟨_,_,steps⟩ := then_iff.mp steps
    obtain ⟨_,_,steps⟩ := then_iff.mp steps
    obtain ⟨_,_,steps⟩ := then_iff.mp steps
    obtain ⟨_,_,steps⟩ := then_iff.mp steps
    obtain ⟨_,_,last⟩ := then_iff.mp steps
    cases (required.mp last).1
    exact ⟨parsed,rfl,(unique hit (super_ready parsed caller n)).2⟩
  · rintro ⟨parsed,rfl,rfl⟩;exact super_ready parsed caller n

end JsProof.Test262.EvalMetaComposition
