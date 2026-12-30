import Test262DateBooleanRead

/-! The comparison trace is quantified over all admissible clocks.
The result is independent of both the instant and the valueOf body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateBoolean
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateHintRealm (fn symbol)
open Conversion (toStringKey valueOfKey)

def check (p : Program) := accepted p.methods p.rows
def Verified (p : Program) : Prop :=
  Installed ∧ ∀ tick, ∃ t, History p.methods tick 0 initial p.rows t ∧
    initial.extendsHeap t ∧ Ready t

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  ⟨installed,fun tick => runs ready ok tick 0⟩

theorem unused (p : Program) (n : Number) :
    check {p with methods:={p.methods with value:=n}} = check p := by
  change accepted {p.methods with value:=n} p.rows = accepted p.methods p.rows
  generalize p.rows = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [accepted,accepted,ih]

end JsProof.Test262.DateBoolean
