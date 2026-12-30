import Test262StringSplitEvalRows

/-! PerformEval is projected to a single literal call in the lexical
environment of the test function. The observer reads all successive
values. No nested source can bind a name or mutate the table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

def allocated (raw : Text) : Bool :=
  valid raw && (normalize raw).any (fun p => (createRx ⟨initial,{}⟩ (source p)).isSome)

def Bound (raw : Text) :=
  Admitted raw ∧ ∃ p literal rx u, Decodes raw p ∧
    Entered ⟨initial,{}⟩ (source p) literal rx u

theorem bound (ok : allocated raw = true) : Bound raw := by
  obtain ⟨good,done⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨admitted good,?_⟩
  cases step : normalize raw with
  | none => rw [step] at done;cases done
  | some p =>
    rw [step] at done
    change (createRx ⟨initial,{}⟩ (source p)).isSome = true at done
    cases created : createRx ⟨initial,{}⟩ (source p) with
    | none => rw [created] at done;cases done
    | some triple =>
      obtain ⟨literal,rx,u⟩ := triple
      exact ⟨p,literal,rx,u,decoded step,entered created⟩

def series (saved : Text) : List Row → Bool
  | [] => true
  | r :: rest => accept saved r && series saved rest

inductive Executed (saved : Text) : List Row → List Text → Prop where
  | done : Executed saved [] []
  | next : Accepted saved r → Executed saved rest codes →
      Executed saved (r :: rest) (r.code :: codes)

theorem executed (ok : series saved rows = true) :
    Executed saved rows (rows.map Row.code) := by
  induction rows with
  | nil => exact .done
  | cons _ _ ih =>
    have ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (accepted yes) (ih rest)

def check (items : Program) : Bool :=
  (produced items).any fun p => allocated p.sample && series p.sample p.rows

def Verified (items : Program) :=
  ∃ p, produced items = some p ∧ Bound p.sample ∧
    Executed p.sample p.rows (p.rows.map Row.code)

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases eq : produced items with
  | none => rw [eq] at ok;cases ok
  | some p =>
    rw [eq] at ok
    have ⟨ready,ran⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨p,eq,bound ready,executed ran⟩

end JsProof.Test262.StringSplitEval
