import ObjectDateArgument
import Test262DateCopySlot

/-! Agreement with the earlier Date-copy interface. A callback may change
ordinary object data but does not mutate internal Date slots here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DateArgument
open Objects Objects.Dates
open GeneratorMeta (V)
variable {S : Type}

def keep (w : World S) (out : Outcome S Epoch) : Objects.Completion Epoch × World S :=
  (out.1,{w with heap := out.2})

def fallback (ops : Conversion.Operations S) (sym : SymbolId) : DateCopy.Fallback S :=
  fun v w => (Argument.fallback ops sym w.heap v).map (keep w)

theorem select (ops : Conversion.Operations S) (sym : SymbolId) (v : V) (w : World S) :
    DateCopy.select (fallback ops sym) v w = (Argument.run ops sym w v).map (keep w) := by
  rw [DateCopy.select,Argument.run]
  cases w.slot v with
  | none => rfl
  | some pair =>
    obtain ⟨i,e⟩ := pair
    cases e <;> rfl

theorem agrees {ops : Conversion.Operations S} {sym : SymbolId} {v w out}
    (ran : Argument.Steps ops sym w v out) :
    DateCopy.select (fallback ops sym) v w = some (keep w out) := by
  rw [select,Argument.run_iff.mpr ran]
  rfl

end JsProof.Test262.DateArgument
