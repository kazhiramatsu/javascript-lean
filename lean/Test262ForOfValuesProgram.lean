import Test262ForOfValuesNested
import Test262ForOfValuesCustom
import Test262ForOfValuesText

/-!
The observed stream must match every source comparison and the
final count. Repeated assignment sets one stable later expectation.
In the nested program both generator invocations share the same code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
structure Pattern where
  first : Scalar
  later : Scalar
  count : Nat
  deriving Lean.ToExpr

def Pattern.accept (p : Pattern) : List Scalar → Bool
  | [] => false
  | x::xs => decide (p.count = xs.length+1 ∧ p.first = x) &&
      xs.all (fun v => decide (v = p.later))

theorem pattern_iff {p : Pattern} {vs} :
    p.accept vs = true ↔ ∃ xs, vs = p.first :: xs ∧ p.count = xs.length+1 ∧
      ∀ v ∈ xs, v = p.later := by
  cases vs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,bad,_⟩; cases bad
  | cons x xs =>
    rw [Pattern.accept,Bool.and_eq_true,decide_eq_true_iff,Values.checked_all]
    constructor
    · rintro ⟨⟨count,rfl⟩,all⟩
      exact ⟨_,rfl,count,fun v hv => of_decide_eq_true (all v hv)⟩
    · rintro ⟨_,eq,count,all⟩
      cases eq
      exact ⟨⟨count,rfl⟩,fun v hv => decide_eq_true (all v hv)⟩

def innerOK (inner : Pattern) (row : Row) :=
  match row.inner with
  | none => false
  | some ys => inner.accept ys

def checkGrid (outer inner : Pattern) (rows : List Row) :=
  outer.accept (rows.map Row.outer) && rows.all (innerOK inner)

theorem marked {rows outer inner}
    (ok : checkGrid outer inner rows = true) :
    outer.accept (rows.map Row.outer) = true ∧
      ∀ r ∈ rows, ∃ ys, r.inner = some ys ∧ inner.accept ys = true := by
  rw [checkGrid,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨ok.1,?_⟩
  intro r mem
  have accepted := ok.2 r mem
  rw [innerOK] at accepted
  cases h : r.inner with
  | none => rw [h] at accepted; cases accepted
  | some ys =>
    rw [h] at accepted
    exact ⟨_,rfl,accepted⟩

inductive Producer where
  | generate (xs : List Scalar)
  | custom (delta limit : Nat)
  | string (s : Text)
  deriving Lean.ToExpr

def Producer.values (p : Producer) (count : Nat) : Option (List Scalar) :=
  match p with
  | .generate xs => ordinary xs
  | .custom delta limit => generic delta limit count
  | .string s => do
    let output ← iterText s
    pure output.state.localState.events

inductive Program where
  | flat (producer : Producer) (expected : List Scalar) (count : Nat)
  | nested (xs : List Scalar) (outer inner : Pattern)
  deriving Lean.ToExpr

inductive Report where
  | flat (xs : List Scalar)
  | nested (rows : List Row)

def evaluate : Program → Option Report
  | .flat p _ n => (p.values n).map .flat
  | .nested xs _ _ => (grid xs xs).map .nested

def accept : Program → Report → Bool
  | .flat _ expected n,.flat xs => decide (xs = expected ∧ xs.length = n)
  | .nested _ outer inner,.nested rs => checkGrid outer inner rs
  | _,_ => false

theorem flat_iff {p expected count} :
    (∃ r, evaluate (.flat p expected count) = some r ∧
      accept (.flat p expected count) r = true) ↔
    p.values count = some expected ∧ expected.length = count := by
  constructor
  · rintro ⟨r,computed,ok⟩
    rw [evaluate] at computed
    cases h : p.values count with
    | none => rw [h] at computed; cases computed
    | some xs =>
      rw [h] at computed
      cases computed
      obtain ⟨same,len⟩ := of_decide_eq_true
        (show decide (xs = expected ∧ xs.length = count) = true from ok)
      subst xs
      exact ⟨rfl,len⟩
  · rintro ⟨h,len⟩
    exact ⟨.flat expected,by rw [evaluate,h]; rfl,decide_eq_true ⟨rfl,len⟩⟩

theorem text_values (s : Text) (n) : Producer.values (.string s) n = some (tokens s) := by
  rw [Producer.values,iterText,execute_exact]
  change some (List.map id (tokens s)) = _
  rw [unchanged]

end JsProof.Test262.ForOf.Sequence
