import ObjectTypedWith
import FlowTypedRangeHooks

/-! The bound for a negative replacement index is computed from the
captured length. The second check uses the state after both conversions,
which may now have a detached or a differently sized buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TypedRanges
open Linear (Code effect sequence)
open Objects (Heap)
open Objects.TypedArrays.Ranges (Ops)
open Objects.TypedArrays.Replacement (Checked plan decideIndex checked_iff)
open Objects.ArraySearch (truncate)
open Test262.TypedPrimitiveComposition (after after_effect)
variable {S : Type} {port : Port S} {ops : Ops S} {h t : Heap S}
  {i v : Objects.Value} {out : Objects.Completion Objects.TypedArrays.Replacement.Plan}

abbrev Decision := Objects.TypedArrays.Replacement.Plan

def arguments (port : Port S) (n : Nat) (i v : Objects.Value) : Action S Decision :=
  after (port.number i) fun x =>
  after (port.scalar v) fun y =>
    port.check.bind fun size => .done (.normal (decideIndex n (truncate x) y size))

theorem arguments_effect (m : Models port ops) (n : Nat) (i v : Objects.Value) (h : Heap S) :
    effect (arguments port n i v) h = Objects.TypedArrays.Replacement.convert ops n h i v := by
  unfold arguments Objects.TypedArrays.Replacement.convert
  apply after_effect (m.number i h)
  intro x mid
  apply after_effect (m.scalar v mid)
  intro y last
  rw [sequence,m.check]
  rfl

def replacement (port : Port S) (i v : Objects.Value) : Action S Decision :=
  port.check.bind fun
    | none => .done .typeError
    | some n => arguments port n i v

theorem replacement_effect (m : Models port ops) (i v : Objects.Value) (h : Heap S) :
    effect (replacement port i v) h = plan ops h i v := by
  rw [replacement,sequence,m.check,plan]
  cases ops.check h with
  | none => rfl
  | some n => exact arguments_effect m n i v h

theorem replacement_iff (m : Models port ops) :
    VM.Trace Linear.expansion (VM.start (replacement port i v) h) (VM.start (.done out) t) ↔
      Checked ops h i v (out,t) := by
  rw [Linear.trace_iff,replacement_effect m,checked_iff]

end JsProof.Flow.TypedRanges
