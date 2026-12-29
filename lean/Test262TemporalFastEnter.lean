import Test262TemporalFastTrial

/-!
Resolve comparisons against the outer binding, or construct the callback's
receiver after the getter probes have been installed. The prototype lookup
and the ordinary Temporal brand check preserve the heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

open TemporalInvalid (MemberLookup Enters New)

inductive Entered (r : Realm) (s : Site) (xs : Scope) (e : Env)
    (w : World S) (i : ObjectId) : Task → Option Payload → World S → Prop where
  | copy : s.op = .fromString → Entered r s xs e w i .copy none w
  | compare : s.op = .compare → find name xs = some a → e name = some j →
      Ready r w s.family j → a.evaluate = some y → w.internal j = some y →
      Entered r s xs e w i (.compare left name) (some y) w
  | member : (s.op = .equals ∨ s.op = .since ∨ s.op = .until) →
      New r w a j t → MemberLookup r s t j → Enters s t j [.object i] →
      Ready r t s.family j → t.internal j = some y →
      Entered r s xs e w i (.member a) (some y) t

variable {S : Type} {s : Site} {r : Realm} {w u t z : World S}
  {xs : Scope} {e : Env} {i : ObjectId} {c : Trial} {v : Gift}
  {peer : Option Payload} {out : ISO.Result} {task : Task}

theorem enabled {p : Prop} [Decidable p] {v : Unit} (h : (guard p : Option Unit) = some v) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

theorem enter (i : ObjectId) (live : Live r s w) (frame : Frame r w s.family xs e)
    (hit : operand s xs task = some peer) :
    ∃ u, Entered r s xs e w i task peer u ∧ w.extendsHeap u := by
  cases task with
  | copy =>
    rw [operand] at hit
    split at hit
    next family => cases hit; exact ⟨_,.copy family,World.unchanged _⟩
    next => cases hit
  | compare first k =>
    rw [operand] at hit
    obtain ⟨_,g,hit⟩ := Exact.next hit
    obtain ⟨a,address,hit⟩ := Exact.next hit
    obtain ⟨_,_,hit⟩ := Exact.next hit
    obtain ⟨_,value,hit⟩ := Exact.next hit
    cases hit
    obtain ⟨_,id,ready,loaded⟩ := frame k a address
    exact ⟨_,.compare (enabled g) address id ready value
      (loaded.trans value),World.unchanged _⟩
  | member a =>
    rw [operand] at hit
    obtain ⟨_,g,hit⟩ := Exact.next hit
    obtain ⟨_,fam,hit⟩ := Exact.next hit
    obtain ⟨_,value,hit⟩ := Exact.next hit
    cases hit
    have methods := enabled g
    have member : s.op.proto = true := by rcases methods with h|h|h <;> rw [h] <;> rfl
    have ok : TemporalInvalid.appropriate s.family a = true := by
      rw [TemporalInvalid.appropriate,value,decide_eq_true (enabled fam)]
      rfl
    obtain ⟨j,u,made,ready,wu⟩ := TemporalInvalid.new_value r w ok
    exact ⟨_,.member methods made (ready.method (live.preserved wu) member)
      (TemporalInvalid.enters ready _) ready
      ((content made (World.unchanged _)).trans value),wu⟩

theorem Entered.peerValid {first name y}
    (entry : Entered r s xs e w i (.compare first name) (some y) u) :
    y.valid = true := by
  cases entry with
  | compare _ _ _ _ value _ => exact (TemporalConstruct.valid value).2.2.2

end JsProof.Test262.TemporalFast
