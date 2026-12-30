import Test262ShadowEffectsTrap

/-!
Observable effects include the capture sequence, order of calls and
retention of scope state after a proxy-triggered error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

structure Pair where
  a : Datum
  b : Datum
  right : Datum
  wantRight : Datum
  left : Datum
  wantLeft : Datum
  deriving Repr, Lean.ToExpr

def start : W := ⟨2,{}⟩
def first := (record start 1).fresh.fresh
def second := (record first 1).fresh.fresh
def third := record second 1

def Pair.Effect (p : Pair) :=
  Applies run 2 start factory .undef [.data p.a] (.normal (.fn (saved p.a 2)),first) ∧
  Applies run 2 first factory .undef [.data p.b] (.normal (.fn (saved p.b 4)),second) ∧
  (saved p.a 2).id ≠ (saved p.b 4).id ∧
  Correct .times p.b p.right p.wantRight ∧
  Applies run 2 second (saved p.b 4) .undef [.data p.right] (.normal (.data p.wantRight),third) ∧
  Correct .times p.a p.left p.wantLeft ∧
  Applies run 2 third (saved p.a 2) .undef [.data p.left] (.normal (.data p.wantLeft),record third 1)

inductive Trace where
  | refs (s : Text) (result : Datum)
  | sum (a b c result : Datum)
  | scope (red x inside outside : Datum)
  | proxy (length : Datum)
  | curry (p : Pair)
  deriving Repr, Lean.ToExpr

def Trace.Expected : Trace → Prop
  | .refs _ d => d = .flag true
  | .sum a b c d => formula a b c = some d
  | .scope r x i o => i = r ∧ o = x
  | .proxy d => d = asNum 1
  | .curry p => compute .times p.b p.right = some p.wantRight ∧
      compute .times p.a p.left = some p.wantLeft

def Trace.Effect : Trace → Prop
  | .refs s d =>
    xValue (target (.inspect s)) = .text s ∧
    Applies run 2 (initial {}) (red (.inspect s)) .undef
      [.fn (blue .add),.fn (blue .add),.fn (red (.inspect s))]
      (.normal (.data d),⟨6,{calls:=[1]}⟩)
  | .sum a b c d => Formula a b c d
  | .scope r x i o => Applies run 4 (initial {red:=r}) (red (.invokeThenRead x)) .undef
      [.fn (blue .write)] (.normal (.data i),⟨4,⟨o,r,[0,1]⟩⟩)
  | .proxy _ => Trap.Seen
  | .curry p => p.Effect

theorem retained {t : Trace} (ok : t.Expected) : t.Effect := by
  cases t with
  | refs s d =>
    cases ok
    exact ⟨rfl,(separation s 0).2.2.2⟩
  | sum => exact formula_correct ok
  | scope =>
    obtain ⟨rfl,rfl⟩ := ok
    exact scope _ _ 0
  | proxy => exact Trap.trap_effects
  | curry p =>
    obtain ⟨hr,hl⟩ := ok
    exact ⟨fresh_capture _ _ 0,fresh_capture _ _ 0,(show (3:Nat) ≠ 5 by decide),exact_result hr,
      calculated _ _ hr,exact_result hl,calculated _ _ hl⟩

instance (t : Trace) : Decidable t.Expected := by
  cases t <;> unfold Trace.Expected <;> infer_instance

structure Program where
  kind : Text
  trace : Trace
  deriving Repr, Lean.ToExpr

def approved (enabled : Bool) (p : Program) :=
  decide (enabled = true ∧ p.kind = ascii "function" ∧ p.trace.Expected)

def Observed (enabled : Bool) (p : Program) :=
  (enabled = true ∧ p.kind = ascii "function" ∧ p.trace.Expected) ∧
  ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧
  p.trace.Effect

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,ShadowBase.created _,retained h.2.2⟩,fun h => h.1⟩

end JsProof.Test262.ShadowEffects
