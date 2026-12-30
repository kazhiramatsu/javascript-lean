import Test262RelationalEffectsOrder

/-!
The two-assertion client observes the boolean and reads the post-conversion global. The mixed client throws exactly on a true comparison and its second var initializer rebinds object. The unreachable first literal has no escaped references.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationalEffects
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)
open Relational (Op)
open BinaryScript (primitiveLess)

structure Row where
  value : Datum
  string : Datum
  literal : Text
  deriving Repr, Lean.ToExpr

def Row.trial (first : Bool) (r : Row) : Trial :=
  .mixed first r.value r.string (.text r.literal)

inductive Program where
  | observed (a b : Method) (x y : Number) (op : Relational.Op) (expected seen : Bool)
  | mixed (p q : Row)
  deriving Repr, Lean.ToExpr

def check (s : Trial) (op : Relational.Op) (expected : Bool) (access : Option Bool) : Bool := Id.run do
  let some (.normal actual,h) := evaluate s op | return false
  if let some expectedAccess := access then
    let some (.normal (.primitive (.flag flag)),_) := getGlobal h "accessed" | return false
    return decide (actual = expected ∧ flag = expectedAccess)
  return decide (actual = expected)

theorem success {s op expected} : check s op expected none = true ↔ Compares s op expected := by
  constructor
  · intro ok
    cases run : evaluate s op with
    | none => rw [check,run] at ok; contradiction
    | some pair =>
      obtain ⟨c,h⟩ := pair
      rw [check,run] at ok
      cases c with
      | typeError | throwValue _ => contradiction
      | normal v =>
        have eq : v = expected := of_decide_eq_true ok
        subst v
        exact (evaluate_iff.mp run).2
  · intro comp
    rw [check,evaluate_iff.mpr ⟨rfl,comp⟩]
    exact decide_eq_true rfl

theorem marked {a b x y op expected seen} :
    check (.marked a b x y) op expected (some seen) = true ↔
      Compares (.marked a b x y) op expected ∧ seen = true := by
  constructor
  · intro ok
    cases run : evaluate (.marked a b x y) op with
    | none => rw [check,run] at ok; contradiction
    | some pair =>
      obtain ⟨c,h⟩ := pair
      rw [check,run] at ok
      cases c with
      | typeError | throwValue _ => contradiction
      | normal v =>
        obtain ⟨rfl,comp⟩ := evaluate_iff.mp run
        have eq : v = expected ∧ true = seen := of_decide_eq_true ok
        cases eq.1
        exact ⟨comp,eq.2.symm⟩
  · rintro ⟨comp,rfl⟩
    rw [check,evaluate_iff.mpr ⟨rfl,comp⟩]
    exact decide_eq_true (show expected = expected ∧ true = true from ⟨rfl,rfl⟩)

def approved : Program → Bool
  | .observed a b x y op expected seen =>
    check (.marked a b (.number x) (.number y)) op expected (some seen)
  | .mixed p q => check (p.trial false) .lt false none && check (q.trial true) .lt false none

inductive Runs : Program → Prop where
  | observed : Compares (.marked a b (.number x) (.number y)) op expected →
      Runs (.observed a b x y op expected true)
  | mixed {p q : Row} : Compares (p.trial false) .lt false →
      Compares (q.trial true) .lt false → Runs (.mixed p q)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · cases p with
    | observed =>
      rw [approved,marked]
      rintro ⟨h,rfl⟩
      exact .observed h
    | mixed =>
      rw [approved,Bool.and_eq_true,success,success]
      exact fun h => .mixed h.1 h.2
  · intro ok
    cases ok with
    | observed h => exact marked.mpr ⟨h,rfl⟩
    | mixed l r => rw [approved,Bool.and_eq_true,success,success]; exact ⟨l,r⟩

theorem greater_iff : Runs (.observed a b x y .gt v seen) ↔
    v = x.gt y ∧ seen = true := by
  constructor
  · intro ok
    cases ok with | observed h => exact ⟨h.unique (numeric a b x y).1,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .observed (numeric a b _ _).1

theorem less_equal_iff : Runs (.observed a b x y .le v seen) ↔
    v = x.le y ∧ seen = true := by
  constructor
  · intro ok
    cases ok with | observed h => exact ⟨h.unique (numeric a b x y).2,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .observed (numeric a b _ _).2

end JsProof.Test262.RelationalEffects
