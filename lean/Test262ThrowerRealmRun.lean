import Test262ThrowerRealmCall

/-! The reader resolves each descriptor variable to the frame actually
named in its initializer. Reading one frame twice does not select the
other frame. Every claimed observation is checked in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ThrowerRealm
open Values (Text)
open ThrowType (Side)

structure Reference where
  frame : Frame
  side : Side
  deriving Repr, Lean.ToExpr

def Reference.read (a : Reference) := a.frame.select a.side

inductive Claim where
  | throws (r : Reference) (wanted : Home)
  | same (a b : Reference) (wanted : Bool)
  deriving Repr, Lean.ToExpr

def Claim.check : Claim → Bool
  | .throws r wanted => decide ((r.read >>= invoke) = some wanted.typeError)
  | .same a b wanted =>
    match a.read,b.read with
    | some i,some j => (i == j) == wanted
    | _,_ => false

def Observed : Claim → Prop
  | .throws r wanted =>
    (r.read >>= invoke) = some wanted.typeError ∧ r.frame.home = wanted
  | .same a b wanted =>
    (a.read = b.read ↔ wanted = true) ∧ (a.frame.home = b.frame.home ↔ wanted = true)

theorem check_iff (query : Claim) : query.check = true ↔ Observed query := by
  cases query with
  | throws r wanted =>
    rw [Claim.check,Observed,Reference.read,raises,decide_eq_true_eq]
    have eq : some r.frame.home.typeError = some wanted.typeError ↔ r.frame.home = wanted := by
      rw [Option.some.injEq,distinct_errors]
    exact ⟨fun h => ⟨h,eq.mp h⟩,fun h => h.1⟩
  | same a b expected =>
    rw [Claim.check,Observed,Reference.read,Reference.read,shared,accessor,accessor]
    cases a.frame.home <;> cases b.frame.home <;> cases expected <;> decide

inductive Passed : List Claim → Prop where
  | done : Passed []
  | next : Observed c → Passed cs → Passed (c::cs)

theorem all_iff (cs : List Claim) : cs.all Claim.check = true ↔ Passed cs := by
  induction cs with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,check_iff,ih]
    exact ⟨fun ⟨a,b⟩ => .next a b,fun h => by cases h with | next a b => exact ⟨a,b⟩⟩

structure Program where
  first : Text
  second : Text
  claims : List Claim
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  compatible p.first && compatible p.second && !p.claims.isEmpty && p.claims.all Claim.check

def Verified (p : Program) : Prop :=
  Compiled p.first ∧ Compiled p.second ∧ p.claims.isEmpty = false ∧ Passed p.claims

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',all_iff] at ok
  exact ⟨compiled ok.1.1.1,compiled ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.ThrowerRealm
