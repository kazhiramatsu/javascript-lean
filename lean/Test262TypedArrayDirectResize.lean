import Test262TypedArrayDirectReceiver

/-! A tracking Int8Array on a private resizable ArrayBuffer.
The resize hook uses the existing copy-prefix and zero-suffix
operation. Length is observed once before assignment and again
after the write, with both lookups on the original view. Resource
success is an explicit harness assumption. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDirectWrite
open Objects TypedArrays
open TypedArrayWrite (State Layout Primitive Sent send send_iff)
open TypedArrayStates (targetId target)
open TypedArraySetup (Extent)

structure Growth where
  initial : Nat
  limit : Nat
  request : Nat
  key : Key
  returned : Nat
  before : Nat
  after : Nat
  readKey : Key
  expected : Values.Datum
  deriving Repr, Lean.ToExpr

def tracking : TypedArrayStates.Layout := ⟨.int8,0,none⟩

def track (little : Bool) : Layout := ⟨targetId,tracking.view,little⟩

theorem validated_view (n : Nat) :
    validate (tracking.store (.live n)).slots (tracking.store (.live n)).load target =
      .normal (tracking.record (.live n)) :=
  TypedArrayStates.live ((tracking_iff rfl).mpr (Nat.zero_le n))

theorem tracked (n : Nat) : (tracking.record (.live n)).length = some n := by
  rw [TypedArrayStates.Layout.record,tracking_length (v := tracking.view) rfl (Nat.zero_le n)]
  change some ((n - 0) / 1) = _
  rw [Nat.div_one,Nat.sub_zero]

def Growth.start (p : Growth) : State Unit :=
  ⟨.live p.initial,DataViews.zeros,⟨[{},{},{}],()⟩⟩

def Growth.extent (p : Growth) : Extent := ⟨p.initial,p.limit⟩

def Growth.result (p : Growth) := p.extent.resize p.request true

def Growth.resized (p : Growth) (s : State Unit) : State Unit :=
  {s with
    capacity := .live p.result.2.bytes
    bytes := TypedArrayResize.reallocate p.extent p.result s.bytes}

def Growth.coerce (p : Growth) : Primitive Unit := fun id s =>
  if id = 2 ∧ s.capacity = .live p.initial ∧ p.result.1 = true then
    some (.normal (.number (.ofNat p.returned)),p.resized s)
  else none

def Growth.Ready (p : Growth) :=
  p.initial ≤ p.limit ∧ p.limit ≤ 64 ∧ p.result.1 = true ∧
    (tracking.record (.live p.initial)).length = some p.before

def Growth.ready (p : Growth) :=
  decide (p.initial ≤ p.limit ∧ p.limit ≤ 64 ∧ p.result.1 = true ∧
    (tracking.record (.live p.initial)).length = some p.before)

theorem Growth.coerced (p : Growth) (ok : p.Ready) :
    p.coerce 2 p.start = some (.normal (.number (.ofNat p.returned)),p.resized p.start) ∧
    p.request ≤ p.limit ∧ (p.resized p.start).capacity = .live p.request ∧
    TypedArrayResize.ZeroBlock (p.resized p.start).bytes := by
  have yes := ok.2.2.1
  have size := ((p.extent.changed p.request true).1.mp yes).2
  refine ⟨ite_eq_left ⟨rfl,rfl,yes⟩,size,?_,TypedArrayResize.zero_resize (h := DataViews.zeros) (fun _ => rfl) p.extent p.result⟩
  change Capacity.live (p.extent.resize p.request true).2.bytes = _
  rw [Extent.resize,ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨rfl,decide_eq_true size⟩)]

def Growth.post (p : Growth) (little : Bool) (s : State Unit) :=
  let a := (track little).snapshot s
  decide (a.record.length = some p.after ∧
    TypedArrayIndex.fetch poison a s.heap p.readKey target 0 =
      some (.normal (.primitive p.expected),s.heap))

def Growth.Observed (p : Growth) (little : Bool) (s : State Unit) :=
  let a := (track little).snapshot s
  a.record.length = some p.after ∧ ∃ entry, TypedArrayIndex.Lookup a s.heap p.readKey 0 entry ∧
    Read poison s.heap target (entry.map Found.descriptor) (.normal (.primitive p.expected),s.heap)

theorem Growth.post_iff (p : Growth) (little : Bool) (s : State Unit) :
    p.post little s = true ↔ p.Observed little s := by
  dsimp only [post,Observed]
  rw [decide_eq_true_eq,TypedArrayIndex.fetch_iff]

def Growth.run (p : Growth) (little : Bool) :=
  p.ready && match send p.coerce poison (track little) p.start 1 targetId p.key (.object 2) target with
  | some (.normal true,t) => p.post little t
  | _ => false

def Growth.Passed (p : Growth) (little : Bool) :=
  p.Ready ∧ ∃ t, Sent p.coerce poison (track little) p.start 1 targetId p.key (.object 2) target
    (.normal true,t) ∧ p.Observed little t

theorem Growth.run_iff (p : Growth) (little : Bool) : p.run little = true ↔ p.Passed little := by
  rw [run,Bool.and_eq_true,ready,decide_eq_true_eq]
  constructor
  · rintro ⟨size,ok⟩
    cases hit : send p.coerce poison (track little) p.start 1 targetId p.key (.object 2) target with
    | none => rw [hit] at ok;cases ok
    | some out =>
      rw [hit] at ok
      obtain ⟨answer,t⟩ := out
      cases answer with
      | typeError | throwValue => cases ok
      | normal yes =>
        cases yes with
        | false => cases ok
        | true => exact ⟨size,t,send_iff.mp hit,(p.post_iff little t).mp ok⟩
  · rintro ⟨size,t,done,seen⟩
    rw [send_iff.mpr done]
    exact ⟨size,(p.post_iff little t).mpr seen⟩

end JsProof.Test262.TypedArrayDirectWrite
