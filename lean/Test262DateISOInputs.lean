import Test262DateISORealm
import Test262DatePrecisionFields
import Test262DescriptorRules

/-!
Date.UTC is a static method. Its Number result is passed through the
single-argument constructor a second time. For a multi-argument local
constructor with a nonfinite input, the calendar fails before any
timezone adjustment. Finite local inputs require a separate host policy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateISO
open Objects Objects.Dates
open DateFields (Term)
open DateISORealm (realm)
open GeneratorMeta (key)

inductive Source where
  | utc (args : List Term)
  | single (n : Term)
  | parts (first second : Term) (rest : List Term)
  deriving Lean.ToExpr

def initial := DateISORealm.world () []

def eval : Source → Option Epoch
  | .utc args => do
    let x ← DatePrecision.compute args
    let y ← fromNumber (DateFields.result x)
    guard (decide (DateRounding.clip y = x))
    return x
  | .single term => DatePrecision.construct [term]
  | .parts first second rest => do
    let xs := first::second::rest
    let ns ← DateFields.convert (DateFields.fill DateFields.defaults xs)
    guard (integers ns).isNone
    return .invalid

inductive Computed : Source → Epoch → Prop where
  | utc : IntrinsicOwn.Reads initial.heap 0 (key "UTC") (.object 22) →
      realm.calls 22 = true → DatePrecision.Computed xs x →
      fromNumber (DateFields.result x) = some y → DateRounding.clip y = x →
      Computed (.utc xs) x
  | single : DatePrecision.Constructed [term] x → Computed (.single term) x
  | failed : DateFields.Converted (DateFields.fill DateFields.defaults (a::b::tail)) ns →
      ns.length = 7 → Epoch.invalid ∈ ns → Computed (.parts a b tail) .invalid

theorem computed {input e} (ok : eval input = some e) : Computed input e ∧ e.Valid := by
  cases input with
  | utc args =>
    rw [eval] at ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp rest
    cases eq
    have result := DatePrecision.computed ran
    exact ⟨.utc (IntrinsicOwn.HasSlot.read (DateISORealm.ready () []).utc) rfl result read
      (of_decide_eq_true same),result.valid⟩
  | single term =>
    have correct := DatePrecision.constructed (args := [term]) ok
    exact ⟨.single correct.1,correct.2⟩
  | parts a b tail =>
    rw [eval] at ok
    obtain ⟨xs,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨bad,eq⟩ := DescriptorScripts.guard_then.mp rest
    cases eq
    have conv := DateFields.converted ran
    cases h : integers xs with
    | some => rw [h] at bad; cases bad
    | none => exact ⟨.failed conv (conv.length.trans (DateFields.length_fill _ _))
        (DateFields.invalid h),trivial⟩

end JsProof.Test262.DateISO
