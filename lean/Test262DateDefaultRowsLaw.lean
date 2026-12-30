import Test262DateDefaultRowsArithmetic

/-! Each accepted assertion follows from the chosen operator, a conversion in the actual realm and the wanted SameValue comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

inductive Probe where
  | equal (right : Option Nat) (expect : Bool)
  | plus (right : Option Nat) (expect : Sum)
  | read (wanted : Nat)
  | member (wanted : Bool)
  | direct (label : Text) (field : Nat) (wanted : Bool)
  deriving Lean.ToExpr

structure Row where
  change : Change
  probe : Probe
  deriving Lean.ToExpr

def context (h : Host) : Option Table → Frame
  | none => bare h
  | some b => joined h b

def directOK : Change → Text → Bool → Bool
  | .string (.text x),s,b => decide (x = s) && b
  | _,_,_ => false

def Row.check (b : Option Table) (r : Row) :=
  match r.probe with
  | .equal right expect => loose r.change right expect
  | .plus right expect => addition r.change right expect
  | .read n => decide (b.bind (fun a => find a r.change) = some n)
  | .member yes => yes && (b.bind (fun a => find a r.change)).isSome
  | .direct label _ yes => directOK r.change label yes

inductive Observed (h : Host) (o : Origin) (c : Change) :
    Option Table → Probe → Prop where
  | equal : Equal (context h b) o c v wanted → Observed h o c b (.equal v wanted)
  | plus : DynamicSum (context h b) o c v wanted → Observed h o c b (.plus v wanted)
  | read : Indexed h o b c n →
      Harness.Returns (some true) (.number (.ofNat n)) (.number (.ofNat wanted)) →
      Observed h o c (some b) (.read wanted)
  | member : Indexed h o b c n →
      Harness.Returns (some true) (.flag true) (.flag wanted) →
      Observed h o c (some b) (.member wanted)
  | direct : HasInline h o c label v →
      Harness.Returns (some true) (.flag true) (.flag wanted) →
      Observed h o c b (.direct label v wanted)

theorem direct_ok {c label yes} (ok : directOK c label yes = true) (h : Host)
    (o : Origin) (b : Option Table) (v : Nat) :
    Observed h o c b (.direct label v yes) := by
  cases c <;> try cases ok
  rename_i s
  cases s <;> try cases ok
  obtain ⟨eq,rfl⟩ := Bool.and_eq_true_iff.mp ok
  cases of_decide_eq_true eq
  exact .direct (inlineHit h o _ v) (same _)

theorem observed {r : Row} {b} (ok : Row.check b r = true) (h : Host) (o : Origin) :
    Observed h o r.change b r.probe := by
  obtain ⟨c,p⟩ := r
  cases p with
  | equal => exact .equal (loose_ok ok _ _)
  | plus => exact .plus (addition_ok ok _ _)
  | read n =>
    cases b with
    | none => cases ok
    | some t =>
      have hit : find t c = some n := of_decide_eq_true ok
      exact .read (indexed hit h o) (same _)
  | member yes =>
    obtain ⟨rfl,test⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | none => cases test
    | some t =>
      change (find t c).isSome = true at test
      cases eq : find t c with
      | none => rw [eq] at test; cases test
      | some => exact .member (indexed eq h o) (same _)
  | direct => exact direct_ok ok _ _ _ _

end JsProof.Test262.DateDefaultRows
