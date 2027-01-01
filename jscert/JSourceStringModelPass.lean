import JSourceStringModelRead

/-! Replay the obligations at the actual Test262 StringExotic.Pass
entry point for all helper choices, power operands and script modes.
Resolves retains the operand-specific Math.pow contract. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

open JsProof.Test262 (LexedWith)
open JsProof.Test262.BigIntMethod (Visits)

def ByteIndex.Checked (p : Setup) : Assertion → Prop
  | .same q d => ∃ name, Resolves q name ∧ ByteIndex.ReadAt p name d ∧
    ∀ i, i < Arrays.maxLength → Key.string name = Assign.indexKey i →
      ByteIndex.Indexed p i d ∨ ByteIndex.Ordinary p i d
  | .verify name w e c =>
    p.construct = true ∧ p.after = heap p.text ∧ w = false ∧ e = true ∧ c = false ∧
    ∃ u, Probed p.text name u ∧ ∃ i, Key.string name = Assign.indexKey i ∧ i < p.text.length ∧
      (i < 2147483648 → ByteIndex.Corresponds p.text i (some (StringIndex.data u)))

theorem ByteIndex.checked_iff {p : Setup} (made : Created p.text) (set : p.Stored)
    (a : Assertion) : ByteIndex.Checked p a ↔ a.Observed p := by
  cases a with
  | same q d =>
    constructor
    · rintro ⟨name,r,got,_⟩
      exact ⟨name,r,got⟩
    · rintro ⟨name,r,got⟩
      exact ⟨name,r,got,fun _ small key => ByteIndex.classify made set small key got⟩
  | verify name w e c =>
    constructor
    · rintro ⟨con,heapEq,wEq,eEq,cEq,u,probe,_⟩
      exact ⟨con,heapEq,wEq,eEq,cEq,u,probe⟩
    · rintro ⟨con,heapEq,wEq,eEq,cEq,u,probe⟩
      exact ⟨con,heapEq,wEq,eEq,cEq,u,probe,ByteIndex.probed made probe⟩

theorem ByteIndex.visits_iff {p : Setup} (made : Created p.text) (set : p.Stored)
    (xs : List Assertion) :
    Visits (ByteIndex.Checked p) xs ↔ Visits (Assertion.Observed p) xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => .nil⟩
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | cons head tail => exact .cons ((ByteIndex.checked_iff made set a).mp head) (ih.mp tail)
    · intro h
      cases h with
      | cons head tail => exact .cons ((ByteIndex.checked_iff made set a).mpr head) (ih.mpr tail)

structure ByteIndex.Verified (helpers : Bool) (p : JsProof.Test262.StringExotic.Program) : Prop where
  includeMatched : p.tests.any helper = helpers
  present : p.tests.isEmpty = false
  createdObject : Created p.setup.text
  initialized : p.setup.Stored
  tested : Visits (ByteIndex.Checked p.setup) p.tests

theorem ByteIndex.verified_iff {helpers : Bool} {p : JsProof.Test262.StringExotic.Program} :
    ByteIndex.Verified helpers p ↔ JsProof.Test262.StringExotic.Verified helpers p := by
  constructor
  · rintro ⟨inc,nonempty,made,set,seen⟩
    exact ⟨inc,nonempty,made,set,(ByteIndex.visits_iff made set p.tests).mp seen⟩
  · rintro ⟨inc,nonempty,made,set,seen⟩
    exact ⟨inc,nonempty,made,set,(ByteIndex.visits_iff made set p.tests).mpr seen⟩

def ByteIndex.Bound (helpers : Bool) (powers : List (Nat × Nat))
    (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (JsProof.Test262.DataViewNumericScan.lexCut a b) strict effective ts ∧
    JsProof.Test262.StringExotic.parse ts = some p ∧ operands p = powers ∧
    ByteIndex.Verified helpers p

theorem ByteIndex.pass_iff (helpers : Bool) (powers : List (Nat × Nat))
    (strict : Bool) (effective : String) :
    Pass helpers powers strict effective ↔ ByteIndex.Bound helpers powers strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,tokens,program,uses,ok⟩
    exact ⟨a,b,ts,p,tokens,program,uses,ByteIndex.verified_iff.mpr ok⟩
  · rintro ⟨a,b,ts,p,tokens,program,uses,ok⟩
    exact ⟨a,b,ts,p,tokens,program,uses,ByteIndex.verified_iff.mp ok⟩

/-- The exact universal shape of the three certificates in
test262/StringExotic.lean, preserving the same source in both modes. -/
theorem ByteIndex.certificate_iff (helpers : Bool) (powers : List (Nat × Nat)) (raw : String) :
    (∀ strict, Pass helpers powers strict (JsProof.Test262.script strict raw)) ↔
    (∀ strict, ByteIndex.Bound helpers powers strict (JsProof.Test262.script strict raw)) :=
  forall_congr' fun strict => ByteIndex.pass_iff helpers powers strict _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.checked_iff
#print axioms JsProof.JSCert.Source.ByteIndex.visits_iff
#print axioms JsProof.JSCert.Source.ByteIndex.verified_iff
#print axioms JsProof.JSCert.Source.ByteIndex.pass_iff
#print axioms JsProof.JSCert.Source.ByteIndex.certificate_iff
