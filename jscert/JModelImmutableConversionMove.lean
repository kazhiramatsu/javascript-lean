import JModelImmutableConversionRow
import JModelImmutableTransfer

/-!
Run each transfer form with its actual log. The same conversion is
also observed as a separate argument program. Failed lengths retain
their original buffer and exact failure category.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableConversionMove
open Test262 Test262.BufferConversions Objects Objects.Buffers Objects.Buffers.Lock
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open ImmutableMachine (action ask query)
open ImmutableConversionRow (resolved number)
variable {e : Entry} {a : Resolved} {rows : List Entry}

structure Length (e : Entry) (a : Resolved) : Prop where
  resolved : Ends (ImmutableConversionRow.resolve .transfer e.row) () a ()
  selected : padded e = true ↔ ∃ t, a.padded = some t
  call : ∀ x f, Uses a x f →
    Ends (number x .length) [] (.normal a.value) (f.after .length []) ∧
    Ends (ImmutableTransfer.run .immutable (Lock.receiver 8 none) x.convert)
      [] (frozen none e.row.expected.toNat) (f.after .length [])
  result : inspect (.byteLength false) (some (.array e.row.expected.toNat none)) =
    .normal (sizeValue e.row.expected.toNat)

theorem length_iff : Length e a ↔ GoodLength e a := by
  constructor
  · intro h
    exact ⟨resolved.mp h.resolved,h.selected,
      fun x f used => ImmutableTransfer.exact_iff.mp (h.call x f used).2,h.result⟩
  · intro h
    have ok := resolved.mpr h.value
    exact ⟨ok,h.selected,fun x f used =>
      ⟨ImmutableConversionRow.observed ok used _ _,ImmutableTransfer.exact_iff.mpr
        (h.success x f used)⟩,h.length⟩

structure Table (rows : List Entry) : Prop where
  defaultCall : Ends (ImmutableTransfer.run .immutable (Lock.receiver 8 none) sameLength)
    ([] : Trace) (frozen none 8) []
  success : ∀ e ∈ rows, ∃ a, Length e a
  failure : ∀ x f err, RejectedLength x f err →
    Ends (ImmutableTransfer.run .immutable (Lock.receiver 8 none) x.convert)
      [] ⟨Lock.receiver 8 none,.error err⟩ (f.after .length [])

theorem table_iff : Table rows ↔ Transfers rows := by
  constructor
  · intro h
    exact ⟨ImmutableTransfer.exact_iff.mp h.defaultCall,fun e member =>
      (exists_congr fun _ => length_iff).mp (h.success e member),
      fun x f err bad => ImmutableTransfer.exact_iff.mp (h.failure x f err bad)⟩
  · intro h
    exact ⟨ImmutableTransfer.exact_iff.mpr h.defaults,fun e member =>
      (exists_congr fun _ => length_iff).mpr (h.lengths e member),
      fun x f err bad => ImmutableTransfer.exact_iff.mpr (h.rejected x f err bad)⟩

end JsProof.JSCert.Registered.ImmutableConversionMove
