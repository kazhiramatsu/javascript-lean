import Test262DateHintObject
import Test262Assert

/-!
The tested hint is a primitive string. Counter assertions inspect the
history of successful accessor and function invocations. The two-attempt
bound also ensures the increments are exact Number additions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHint
open Objects Objects.Dates
open Values (Text)
open GeneratorMeta (V)
open DateHintRealm (Captured Loaded constructorPresent)

inductive Expect where
  | text (s : Text)
  | error (typeError : Bool)
  deriving Lean.ToExpr

structure Program where
  literal : Literal
  hint : Text
  expected : Expect
  claims : List (String × Nat)
  deriving Lean.ToExpr

def count (name : String) : List Event → Nat
  | [] => 0
  | e::es => count name es + (if e.binding = name then 1 else 0)

def outcome : Expect → Objects.Completion V → Store → Bool
  | .text expected,.normal (.primitive (.text x)),_ => decide (x = expected)
  | .error typeError,.typeError,h => typeError && constructorPresent h
  | _,_,_ => false

def body (p : Program) :=
  ToPrimitive.run (operations p.literal) (start p.literal).heap
    (.object receiver) (.primitive (.text p.hint))

def check (p : Program) :=
  match body p with
  | some (result,t) => outcome p.expected result t && decide (t.extra.length ≤ 2) &&
      p.claims.all (fun c => decide (count c.1 t.extra = c.2))
  | none => false

inductive Observation (h : Store) : Expect → Objects.Completion V → Prop where
  | ok : Harness.Returns (some true) (.text x) (.text y) →
    Observation h (.text y) (.normal (.primitive (.text x)))
  | caught : DateRealm.Caught DateHintRealm.realm ⟨h,fun _ => none⟩ t →
    Observation h (.error true) .typeError

def Verified (p : Program) :=
  let h := (start p.literal).heap
  Installed p.literal ∧ Captured h ∧ Loaded h ∧
  ∃ (c : Objects.Completion V) (t : Store),
    ToPrimitive.Steps (operations p.literal) h (.primitive (.text p.hint)) (.object receiver)
      (c,t) ∧ Observation t p.expected c ∧ t.extra.length ≤ 2 ∧
    ∀ q ∈ p.claims, count q.1 t.extra = q.2

theorem count_bound (name : String) (es : List Event) : count name es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [count,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem observed {e c t} (ok : outcome e c t = true) : Observation t e c := by
  cases e with
  | error b =>
    cases c with
    | typeError =>
      rw [outcome,Bool.and_eq_true] at ok
      obtain ⟨u,caught⟩ := DateHintRealm.thrown ok.2
      rw [ok.1]; exact .caught caught
    | _ => cases ok
  | text y =>
    cases c with
    | normal x =>
      cases x with
      | primitive d =>
        cases d with
        | text s =>
          have same : s = y := of_decide_eq_true ok
          exact .ok (.sameValue ((Harness.same_iff _ _).mpr (congrArg Values.Datum.text same)))
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok

theorem counted {h : List Event} {cs : List (String × Nat)}
    (ok : cs.all (fun c => decide (count c.1 h = c.2)) = true) :
    ∀ q ∈ cs, count q.1 h = q.2 := by
  induction cs with
  | nil => exact fun _ bad => by cases bad
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro q mem
    cases mem with
    | head => exact ok.1
    | tail _ rest => exact ih ok.2 q rest

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have a := installed p.literal
  refine ⟨a,a.date.captured,a.date.loaded,?_⟩
  unfold check at ok
  cases ran : body p with
  | none => rw [ran] at ok; cases ok
  | some out =>
    obtain ⟨c,t⟩ := out
    rw [ran] at ok
    dsimp only at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨c,t,ToPrimitive.run_iff.mp ran,observed ok.1.1,ok.1.2,counted ok.2⟩

end JsProof.Test262.DateHint
