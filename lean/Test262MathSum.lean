import Test262MathSumRead

/-!
The proof assembles a balanced tree of line derivations and echoes the exact source including each line feed and all comments. A proposal cannot omit an assertion or certify only blank lines.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

def joinText (a b : String) := a ++ ("\n" ++ b)

inductive Spells : String → Program → Prop
  | line : decode line = some item → Spells line [item]
  | both : Spells a xs → Spells b ys → Spells (joinText a b) (xs++ys)

theorem all_append {xs ys : Program} (a : xs.all check = true) (b : ys.all check = true) :
    (xs++ys).all check = true := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    rw [List.cons_append,List.all_cons,a.1,ih a.2]
    rfl

theorem all_iff {p : Program} : p.all check = true ↔ ∀ item ∈ p, Proof item := by
  induction p with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons item xs ih =>
    rw [List.all_cons,Bool.and_eq_true,check_iff,ih]
    constructor
    · rintro ⟨yes,rest⟩ i h
      cases h with
      | head => exact yes
      | tail _ later => exact rest i later
    · exact fun h => ⟨h _ (.head _),fun i hi => h i (.tail _ hi)⟩

theorem has_iff : has p = true ↔ ∃ a, some a ∈ p := by
  induction p with
  | nil =>
    constructor
    · intro h;cases h
    · rintro ⟨_,h⟩;cases h
  | cons item xs ih =>
    cases item with
    | none =>
      rw [has,ih]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨a,.tail _ h⟩
      · rintro ⟨a,h⟩
        cases h with
        | tail _ later => exact ⟨a,later⟩
    | some a => exact ⟨fun _ => ⟨a,.head _⟩,fun _ => rfl⟩

structure Certificate where
  body : String
  items : Program
  spelling : Spells body items
  valid : items.all check = true

def leaf (line : String) (item : Item) (parsed : decode line = some item)
    (ok : check item = true) : Certificate :=
  ⟨line,[item],.line parsed,by rw [List.all_cons,ok];rfl⟩

def join (left right : Certificate) : Certificate :=
  ⟨joinText left.body right.body,left.items ++ right.items,.both left.spelling right.spelling,
    all_append left.valid right.valid⟩

structure Runs (p : Program) : Prop where
  observed : ∃ a, some a ∈ p
  every : ∀ a, some a ∈ p → a.values.length ≤ Objects.Arrays.maxLength ∧ Summed a.values a.expected

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,has_iff,all_iff]
  constructor
  · exact fun h => ⟨h.1,fun a ha => h.2 (some a) ha⟩
  · intro h
    refine ⟨h.observed,?_⟩
    intro item seen
    cases item with
    | none => trivial
    | some a => exact h.every a seen

def Pass (strict : Bool) (source : String) :=
  ∃ header body p, source = script strict (header ++ body) ∧ headerOK header = true ∧
    Spells body p ∧ Runs p

theorem verified (cert : Certificate) {raw header : String} (bind : raw = header ++ cert.body)
    (comment : headerOK header = true) (used : has cert.items = true)
    (strict : Bool) : Pass strict (script strict raw) :=
  ⟨header,cert.body,cert.items,congrArg (script strict) bind,comment,cert.spelling,
    approved_iff.mp (Bool.and_eq_true _ _ |>.mpr ⟨used,cert.valid⟩)⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ header body p, source = script strict (header ++ body) ∧ headerOK header = true ∧
      Spells body p ∧ approved p = true := by
  obtain ⟨header,body,p,bind,comment,spelling,runs⟩ := ok
  exact ⟨header,body,p,bind,comment,spelling,approved_iff.mpr runs⟩

end JsProof.Test262.MathSum
