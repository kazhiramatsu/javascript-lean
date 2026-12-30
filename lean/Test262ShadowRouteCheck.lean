import Test262ShadowRouteDecode

/-!
Attach each dynamic string to the wrapped call that interprets it.
The side-by-side case does not use the optional evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowRoute
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

structure Texts where
  install : Text
  query : Text
  finalQuery : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | counter (nested : Bool) (inputs : Texts) (numbers : List Datum)
  | values (inputs : Texts) (a b c d : Datum) (before after : List Datum)
  deriving Repr, Lean.ToExpr

def Encodes (counter : Bool) (s : Text) (r : Request) :=
  interpret counter s = some r

def Link (counter : Bool) (s : Text) (r : Request) :=
  ∀ w n i out, via true w r = some out ↔
    Applies (run (interpret counter)) (n+2) w (relay i) .undef [.data (.text s)] out

theorem Encodes.link (h : Encodes field s r) : Link field s r := fun w n i _ => routed h w n i

def Program.Expected : Program → Prop
  | .counter _ q xs =>
    Encodes true q.install (.create .store) ∧ Encodes true q.query .load ∧
    Encodes true q.finalQuery .read ∧ xs = [zero,one,one,two,two,zero,zero]
  | .values q a b c d x y =>
    Encodes false q.install (.write c) ∧ Encodes false q.query .read ∧
    Encodes false q.finalQuery .read ∧ x = [a,b,c] ∧ y = [a,d,c]

instance (p : Program) : Decidable p.Expected := by
  cases p <;> unfold Program.Expected Encodes <;> infer_instance

def Program.Effect : Program → Prop
  | .counter nested q _ =>
    Route nested (interpret true) ∧
    evaluate 0 1 (outer zero) (.create .bump) = some (.normal (.fn ShadowRoute.counter),begin) ∧
    (nested = true →
      evaluate 0 1 begin (.create .bridge) = some (.normal (.fn bridge),begin.fresh.fresh) ∧
      Link true q.install (.create .store) ∧ Link true q.query .load ∧ Link true q.finalQuery .read)
  | .values q a b c d _ _ =>
    Writes a b c d ∧ Link false q.install (.write c) ∧ Link false q.query .read ∧
      Link false q.finalQuery .read

theorem effects {p : Program} (h : p.Expected) : p.Effect := by
  cases p with
  | counter =>
    obtain ⟨a,b,c,_⟩ := h
    exact ⟨routed_calls _ _,started.1,fun _ => ⟨started.2,a.link,b.link,c.link⟩⟩
  | values =>
    obtain ⟨a,b,c,_⟩ := h
    exact ⟨written _ _ _ _,a.link,b.link,c.link⟩

def approved (enabled : Bool) (p : Program) := decide (enabled = true ∧ p.Expected)
def Observed (enabled : Bool) (p : Program) :=
  (enabled = true ∧ p.Expected) ∧ p.Effect ∧
    ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧ (1:Realm) ≠ 2

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,effects h.2,ShadowBase.created _,by decide⟩,fun h => h.1⟩

end JsProof.Test262.ShadowRoute
