import Test262ArgumentIteratorFramesOwn
import Test262HarnessDeepRun

/-! The deep comparison observes only primitives, fresh result records and fresh dense arrays. The only nested array that can occur is the single-element destructuring input. Require its actual length and indexed value from the heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

inductive Item where
  | number (n : Nat)
  | array (n : Nat)
  | missing
  deriving Lean.ToExpr

abbrev E := HarnessDeep.Expr
def literal (n : Nat) := HarnessDeep.Expr.literal (.number (.ofNat n))

def Item.expr : Item → E
  | .number n => literal n
  | .array n => .array [literal n]
  | .missing => .literal .undef

def projection (q : Actuals) (h : Store) : V → Option E
  | .primitive x => some (.literal x)
  | .object 1 => do
    guard q.unpack
    guard (decide (Indexed.size h 1 = some 1))
    let .primitive x ← Indexed.read h 1 (Assign.indexKey 0) | none
    return .array [.literal x]
  | _ => none

inductive Projects (q : Actuals) (h : Store) : V → E → Prop
  | literal {v} : Projects q h (.primitive v) (.literal v)
  | array {v} : q.unpack = true → Indexed.size h 1 = some 1 →
      Indexed.read h 1 (Assign.indexKey 0) = some (.primitive v) →
      Projects q h (.object 1) (.array [.literal v])

theorem projected {q h v e} (ok : projection q h v = some e) : Projects q h v e := by
  cases v with
  | primitive => cases ok;exact .literal
  | symbol => cases ok
  | object i =>
    cases i with
    | zero => cases ok
    | succ i =>
      cases i with
      | succ => cases ok
      | zero =>
        rw [projection] at ok
        obtain ⟨_,a,r⟩ := unpack ok
        obtain ⟨_,b,r⟩ := unpack r
        obtain ⟨v,c,r⟩ := unpack r
        cases v with
        | primitive => cases r;exact .array (ScopeEval.allowed a) (of_decide_eq_true (ScopeEval.allowed b)) c
        | _ => cases r

def projectMany (q : Actuals) (h : Store) : List V → Option (List E)
  | [] => some []
  | v::vs => do return (← projection q h v)::(← projectMany q h vs)

inductive Projected (q : Actuals) (h : Store) : List V → List E → Prop
  | done : Projected q h [] []
  | next {v e vs es} : Projects q h v e → Projected q h vs es → Projected q h (v::vs) (e::es)

theorem projected_all {q h vs es} (ok : projectMany q h vs = some es) : Projected q h vs es := by
  induction vs generalizing es with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [projectMany] at ok
    obtain ⟨_,a,r⟩ := unpack ok
    obtain ⟨_,b,r⟩ := unpack r
    cases r
    exact .next (projected a) (ih b)

end JsProof.Test262.ArgumentIteratorFrames
