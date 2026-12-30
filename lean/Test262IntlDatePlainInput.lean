import Test262IntlDatePlainOperand
import Test262DateUtcRun
import ObjectArrayLiteralIterator

/-!
Validate every argument before evaluating the locale-dependent calls. Record the exact Date.UTC timestamp on the text path, and actual traversal of the complete style array on both paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values Objects


open Intl.DatePlain (styles)
open Intl.Options (ascii)

structure Schedule where
  left : Int
  right : Option Int
  baseline : Option Int
  deriving Repr, Lean.ToExpr

def utcTerms (ns : List Nat) := ns.map (DateFields.Term.integer false)

def baseline : Option (List Nat) → Option (Option Int)
  | none => some none
  | some ns => do
    let .finite n ← DateFields.evaluate (utcTerms ns) | none
    return some n

def sources (p : Program) : Option Schedule := do
  let n ← checkOperand p.shape p.left
  let y ← p.right.mapM (checkOperand p.shape)
  let d ← baseline p.reference
  return ⟨n,y,d⟩

def Baseline : Option (List Nat) → Option Int → Prop
  | none,none => True
  | some args,some n => DateStatics.Loads 5 "UTC" (.object 9) ∧
    DateFields.Evaluated (utcTerms args) (.finite n)
  | _,_ => False

def Right (p : Program) (y : Option Int) : Prop :=
  match p.right,y with
  | none,none => True
  | some args,some n => Operand p.shape args n
  | _,_ => False

theorem clock {ref n} (ok : baseline ref = some n) : Baseline ref n := by
  cases ref with
  | none => cases ok; trivial
  | some args =>
    rw [baseline] at ok
    cases h : DateFields.evaluate (utcTerms args) with
    | none => rw [h] at ok;cases ok
    | some e =>
      rw [h] at ok
      cases e <;> cases ok
      exact ⟨DateUtc.method,DateFields.evaluated h⟩

theorem rightDone {p : Program} {y}
    (ok : p.right.mapM (checkOperand p.shape) = some y) : Right p y := by
  unfold Right
  cases h : p.right <;> rw [h] at ok
  · cases ok;trivial
  · unfold Option.mapM at ok
    obtain ⟨n,op,eq⟩ := Assign.map_some ok
    cases eq;exact checked op

def Materialized (p : Program) (q : Schedule) :=
  Operand p.shape p.left q.left ∧ Right p q.right ∧ Baseline p.reference q.baseline

theorem inputs {p q} (ok : sources p = some q) : Materialized p q := by
  obtain ⟨x,l,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,r,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,ref,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨checked l,rightDone r,clock ref⟩

def items (xs : List Text) := xs.map (fun s => Objects.Value.primitive (.text s))
def Visited (xs : List Text) := ∀ (layout : Iteration.Indexed.Layout),
  let h : Heap Unit := ⟨[ArrayJoin.Dense.array id (items xs)],()⟩
  ∃ z, Iteration.Indexed.Collected (Iteration.Indexed.plain layout)
    (Iteration.Indexed.start h 0 .value) (items xs) z ∧ z.cursor.source = none

theorem visits : Visited styles := by
  intro layout
  let h : Heap Unit := ⟨[ArrayJoin.Dense.array id (items styles)],()⟩
  have start : h.node 0 = some (ArrayJoin.Dense.array id (items styles)) := rfl
  obtain ⟨z,iter,_,stop⟩ := Iteration.Indexed.Literal.dense layout start (by decide +kernel)
  exact ⟨z,iter,stop⟩

end JsProof.Test262.IntlDatePlain
