import FlowCoercionPlus
import FlowErrorRules
import FlowConversionCall

/-!
BigInt(value) preserves the heap produced by conversion, including
for a syntax error in the integer grammar or a non-integral Number.
The three native exceptions do not identify arbitrary thrown values.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.ConversionCall
open Objects.Conversion (Operations)
open Objects.Conversion.Exotic (Converts)
open Test262.BigIntConversion (Called)
open SourceConversion (Ready primitive_iff)
variable {sys : Machine} {m : Module} {s t : World} {r : Reply}
  {op : Operations Slots} {sym : Nat} {x : Val}

inductive Applied (op : Operations Slots) (sym : Nat) (h : Heap) (x : Val) :
    Reply → Heap → Prop where
  | type : Converts op sym h (some .number) x (.typeError,u) → Applied op sym h x (.error .typeError) u
  | thrown : Converts op sym h (some .number) x (.throwValue e,u) →
      Applied op sym h x (.error (.throwValue e)) u
  | done : Converts op sym h (some .number) x (.normal v,u) →
      Called v result → bigResult result = some answer → Applied op sym h x answer u

theorem primitive_big {v : Val} :
    Runs sys (Act.lift "BigInt conversion" ((Test262.BigIntConversion.invoke v).bind bigResult))
      s r t ↔ (∃ result, Called v result ∧ bigResult result = some r) ∧ s = t := by
  constructor
  · intro ran
    cases hit : Test262.BigIntConversion.invoke v with
    | none => rw [hit] at ran; cases ran
    | some code =>
      rw [hit] at ran
      change Runs sys (Act.lift _ (bigResult code)) s r t at ran
      cases eq : bigResult code with
      | none => rw [eq] at ran; cases ran
      | some ans =>
        rw [eq] at ran
        cases ran
        exact ⟨⟨code,Test262.BigIntConversion.called_iff.mp hit,eq⟩,rfl⟩
  · rintro ⟨⟨code,h,eq⟩,rfl⟩
    apply Runs.lift
    rw [Test262.BigIntConversion.called_iff.mpr h]
    exact eq

theorem bigint_iff (ready : Ready sys m op sym s (some .number) x) :
    Runs sys (toBig m x) s r t ↔
      ∃ h, Applied op sym s.heap x r h ∧ t = {s with heap := h} := by
  constructor
  · intro ran
    obtain ⟨first,u,one,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨c,h,converted,rfl,rfl⟩ := (primitive_iff ready).mp one
    cases c with
    | typeError => cases last; exact ⟨_,.type converted,rfl⟩
    | throwValue => cases last; exact ⟨_,.thrown converted,rfl⟩
    | normal =>
      obtain ⟨⟨_,called,eq⟩,rfl⟩ := primitive_big.mp last
      exact ⟨_,.done converted called eq,rfl⟩
  · rintro ⟨h,witness,rfl⟩
    cases witness with
    | type converted | thrown converted =>
      exact Runs.aborted ((primitive_iff ready).mpr ⟨_,_,converted,rfl,rfl⟩)
    | done converted called eq =>
      exact Runs.thenDo ((primitive_iff ready).mpr ⟨_,_,converted,rfl,rfl⟩)
        (primitive_big.mpr ⟨⟨_,called,eq⟩,rfl⟩)

theorem number_bigint (n : Values.Number) (z : Int) :
    Runs sys (toBig m (Flow.number n)) s (.ok (big z)) t ↔
      Test262.NumberOps.Exact (.number n) z ∧ s = t := by
  change Runs sys (Act.lift "BigInt conversion" (bigResult (Test262.BigIntConversion.number n)))
    s (.ok (big z)) t ↔ _
  rw [← Test262.BigIntConversion.exact_iff]
  cases Test262.BigIntConversion.number n <;> constructor
  all_goals
    first
    | (intro run; cases run <;> exact ⟨rfl,rfl⟩)
    | (rintro ⟨eq,rfl⟩ <;> cases eq <;> exact .done)

theorem string_bigint (units : Values.Text) (z : Int) :
    Runs sys (toBig m (text units)) s (.ok (big z)) t ↔
      Test262.BigIntText.Literal units z ∧ s = t := by
  change Runs sys (Act.lift "BigInt conversion" (bigResult (Test262.BigIntConversion.fromText units)))
    s (.ok (big z)) t ↔ _
  rw [← Test262.BigIntText.parse_iff,Test262.BigIntConversion.fromText]
  cases Test262.BigIntText.parse units <;> constructor
  all_goals
    first
    | (intro run; cases run <;> exact ⟨rfl,rfl⟩)
    | (rintro ⟨eq,rfl⟩ <;> cases eq <;> exact .done)

theorem invalid_string (units : Values.Text) :
    Runs sys (toBig m (text units)) s (.error .syntaxError) t ↔
      (∀ z, ¬ Test262.BigIntText.Literal units z) ∧ s = t := by
  change Runs sys (Act.lift "BigInt conversion" (bigResult (Test262.BigIntConversion.fromText units)))
    s (.error .syntaxError) t ↔ _
  rw [← Test262.BigIntText.syntax_iff,Test262.BigIntConversion.fromText]
  cases Test262.BigIntText.parse units <;> constructor
  all_goals
    first
    | (intro run; cases run <;> exact ⟨rfl,rfl⟩)
    | (rintro ⟨eq,rfl⟩ <;> cases eq <;> exact .done)

theorem not_integer (n : Values.Number) :
    Runs sys (toBig m (Flow.number n)) s (.error .rangeError) t ↔
      Test262.NumberOps.isInteger (.number n) = false ∧ s = t := by
  change Runs sys (Act.lift "BigInt conversion" (bigResult (Test262.BigIntConversion.number n)))
    s (.error .rangeError) t ↔ _
  rw [← Test262.BigIntConversion.range_iff]
  cases Test262.BigIntConversion.number n <;> constructor
  all_goals
    first
    | (intro run; cases run <;> exact ⟨rfl,rfl⟩)
    | (rintro ⟨eq,rfl⟩ <;> cases eq <;> exact .done)

end JsProof.Flow.ConversionCall
