import Test262SmDelegateObserve

/-!
Program-specific structural equality over the exact supported domain of ordinary result records, plus the protocol traces that explain the actual result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open YieldDelegate
open Values (Text)

/-- Only dense arrays and own enumerable data fields on unmodified ordinary
    objects occur at these deepEqual sites. Missing and own-false are distinct
    key sets. Source numbers are exact nonnegative integers. -/
inductive Deep : List Shape → List Shape → Prop where
  | nil : Deep [] []
  | cell {a b : Shape} (value : a.value = b.value) (ownDone : a.done = b.done)
      (more : Deep xs ys) : Deep (a::xs) (b::ys)

theorem deep_iff {xs ys} : xs = ys ↔ Deep xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cell rfl rfl ih
  · intro ok
    induction ok with
    | nil => rfl
    | @cell _ _ a b eq bit _ ih =>
      cases a;cases b
      dsimp only at eq bit
      cases eq;cases bit;rw [ih]

def direct : List Shape → List Shape
  | [] => []
  | x::xs => if x.finished then [x] else x :: direct xs

def wrapped : List Shape → List Shape
  | [] => []
  | x::xs => if x.finished then [terminal x.value] else x :: wrapped xs

theorem collected {xs} (ok : complete xs = true) :
    direct xs = xs ∧ wrapped xs = xs := by
  induction xs with
  | nil => cases ok
  | cons a xs ih =>
    obtain ⟨v,b⟩ := a
    rw [complete] at ok
    rw [direct,wrapped]
    cases b with
    | none =>
      obtain ⟨a,b⟩ := ih ok
      rw [a,b];exact ⟨rfl,rfl⟩
    | some b =>
      cases b with
      | false =>
        obtain ⟨a,b⟩ := ih ok
        rw [a,b];exact ⟨rfl,rfl⟩
      | true => cases xs with
        | nil => exact ⟨rfl,rfl⟩
        | cons => cases ok

inductive Program where
  | chain (route : Route) (nesting : Nat) (expected : List Shape)
  | loop (style : Style) (initial answer : Nat) (reversed : Bool) (expected : List Shape)
  | getter (v count pulls : Nat) (first : Text) (closed : Shape) (last : Text)
  | args (arity v : Nat) (expected : Shape)
  deriving Lean.ToExpr

def approved : Program → Bool
  | .chain _ _ expected => complete expected
  | .loop style n v rev expected =>
    let got := stream (countdown style v n) v
    if rev then decide (got = expected) else decide (expected = got)
  | .getter v n pulls first closed last =>
    let log := logFor v true 0 n
    decide (pulls = n+1 ∧ log = first ∧ exhausted log = (closed,last))
  | .args argc v expected =>
    decide (arity onEntry = argc ∧ terminal (some v) = expected)

def Runs : Program → Prop
  | .chain r n expected =>
    complete expected = true ∧ Deep expected (direct expected) ∧
    ∃ k, Through r expected (n+1) k ∧ k = expected.length + n ∧ Deep expected (wrapped expected)
  | .loop style n v rev expected =>
    ∃ xs, Iterations style v n xs ∧
      if rev then Deep (stream xs v) expected else Deep expected (stream xs v)
  | .getter v n pulls first closed last =>
    pulls = n+1 ∧ Counted v true 0 n first ∧ exhausted first = (closed,last)
  | .args argc v expected =>
    arity onEntry = argc ∧
    Trace (supply .direct 0 (terminal (some v))) () (Route.direct.start true)
      (receipt .direct true 0 (terminal (some v))) ∧ Deep [terminal (some v)] [expected]

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  cases p with
  | chain r n xs =>
    constructor
    · intro ok
      obtain ⟨one,two⟩ := collected (xs := xs) ok
      exact ⟨ok,deep_iff.mp one.symm,_,chained ok r n,rfl,deep_iff.mp two.symm⟩
    · intro proof;exact proof.1
  | loop style n v rev xs =>
    constructor
    · intro ok
      refine ⟨_,countdown_iff.mp rfl,?_⟩
      cases rev <;> exact deep_iff.mp (of_decide_eq_true ok)
    · rintro ⟨ys,computed,ok⟩
      cases countdown_iff.mpr computed
      cases rev <;> exact decide_eq_true (deep_iff.mpr ok)
  | getter v n pulls first closed last =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro ⟨cnt,eq,done⟩
      cases eq;exact ⟨cnt,counted_iff.mp rfl,done⟩
    · rintro ⟨cnt,exec,done⟩
      cases counted_iff.mpr exec;exact ⟨cnt,rfl,done⟩
  | args argc v result =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro ⟨count,eq⟩
      exact ⟨count,(initial_request v).2.2,.cell (congrArg Shape.value eq) (congrArg Shape.done eq) .nil⟩
    · rintro ⟨count,_,cmp⟩
      exact ⟨count,(List.cons.inj (deep_iff.mpr cmp)).1⟩

end JsProof.Test262.SmDelegate
