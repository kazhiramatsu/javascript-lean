import Test262TypedOtherSetContract

/-!
The receiver operation precedes result and property assertions.
Skip is observable at an unmodifiable receiver because it returns true.
A writable element on the target still does not authorize a receiver
accessor, a read-only receiver property or creation on a closed object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

def localCheck (big : Bool) (t : Trial) (k : Index) (p : Place) : Bool :=
  let h := p.initial big k.key
  let receiver := p.backend k.key
  let mode := if t.hit k then action (receiver.own h) else .skip
  (decide (t.wrapper = false ∧ t.command.chain = p.chain) && p.prefixOK big k.key) &&
    match perform receiver h t.input mode with
    | none => false
    | some (accepted,after) =>
      decide (accepted = t.command.expects) &&
      (p.test big k.key after t.expect && p.side after t.extra)

structure LocalEffect (a : Snapshot) (big : Bool) (t : Trial) (k : Index)
    (p : Place) : Prop where
  tracked : t.input = TypedOtherSet.tracked
  entry : t.command.chain = p.chain
  path : p.Origin big a k.key
  receipt : ∃ mode after,
    Routed a k.key k.number p.id t.input (p.backend k.key)
      (p.initial big k.key) mode t.command.expects after ∧
    p.test big k.key after t.expect = true ∧ p.side after t.extra = true

theorem property_effect {big le : Bool} {a : Snapshot} {e : Element}
    {t : Trial} {k : Index} {p : Place}
    (made : Produced e le (scalar big 0) (scalar big 0) t.doubled a)
    (ok : localCheck big t k p = true) : LocalEffect a big t k p := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨input,path⟩ := of_decide_eq_true same
  refine ⟨by rw [Trial.input,input];rfl,path,Place.origin made.layout.1 valid,?_⟩
  let h := p.initial big k.key
  let backend := p.backend k.key
  let mode := if t.hit k then action (backend.own h) else .skip
  have selected : Selected a k.number backend h mode :=
    selected_iff.mp (made.select k backend h)
  have ne : p.id ≠ a.record.id := by rw [made.layout.1];exact p.diff
  cases run : perform backend h t.input mode with
  | none => rw [run] at rest;cases rest
  | some out =>
    obtain ⟨accepted,after⟩ := out
    rw [run] at rest
    obtain ⟨answer,post⟩ := Bool.and_eq_true_iff.mp rest
    cases of_decide_eq_true answer
    exact ⟨mode,after,⟨k.routed.2,ne,selected,run⟩,Bool.and_eq_true_iff.mp post⟩

/-- The shared dispatch rule applies to any possible destination.
A miss cannot enter an accessor, a proxy trap, or a receiver conversion. -/
theorem invalid {a : Snapshot} {k : Index} (absent : a.descriptor k.number = none)
    {S : Type} (backend : Receiver S) (s : S) (v : Objects.Value) :
    perform backend s v (select a k.number backend s) = some (true,s) := by
  rw [select,absent];rfl

theorem no_setter {a : Snapshot} {k : Index} {i : Nat} (inside : Valid a.record k.number i)
    (v : Objects.Value) (big enumerable : Bool) :
    let p := Place.accessor enumerable
    let backend := p.backend k.key
    let h := p.initial big k.key
    perform backend h v (select a k.number backend h) = some (false,h) := by
  intro p backend h
  have seen : backend.own h = some (.accessor (some 4) (some 5) enumerable true) := by
    cases k <;> rfl
  exact denied inside seen rfl v
end JsProof.Test262.TypedOtherSet
