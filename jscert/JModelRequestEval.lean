import JModelRequestLayer

/-!
Evaluate a single expansion against an explicit interpreter for
subrequests. A successful reduction has exactly the same state and
answer as the corresponding relational derivation for that layer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RequestLayer
open Flow
variable {W Q R A B : Type}
abbrev Interpreter (W Q R : Type) := Q → W → Option (R × W)

def run (op : Interpreter W Q R) : Plan W Q R A → W → Option (A × W)
  | .done a,s => some (a,s)
  | .blocked _,_ => none
  | .read f,s => run op (f s) s
  | .write u rest,_ => run op rest u
  | .request q f,s =>
    (op q s).bind fun result => run op (f result.1) result.2

variable {op : Interpreter W Q R} {p : Plan W Q R A}
  {s t : W} {a : A}

theorem receive (op : Interpreter W Q R) (q : Q) (s : W) : run op (.send q) s = op q s := by
  rw [Plan.send,run]
  cases op q s with
  | none => rfl
  | some pair => cases pair; rfl

theorem sequence (op : Interpreter W Q R) (p : Plan W Q R A) (k : A → Plan W Q R B)
    (s : W) :
    run op (p.bind k) s = (run op p s).bind fun x => run op (k x.1) x.2 := by
  induction p generalizing s with
  | done a | blocked => rfl
  | read f ih => exact ih s s
  | write u p ih => exact ih (s := u)
  | request q f ih =>
    rw [Plan.bind,run,run]
    cases op q s with
    | none => rfl
    | some pair => exact ih pair.1 pair.2

theorem atomic (op : Interpreter W Q R) (f : W → Option (A × W)) (why : String) (s : W) :
    run op (.action f why) s = f s := by
  rw [Plan.action,run]
  cases f s with
  | none => rfl
  | some pair => cases pair; rfl

theorem realize {e : Expansion W Q R} (ok : run op p s = some (a,t))
    (sub : ∀ q s r t, op q s = some (r,t) → Runs (plain e) (e q) s r t) :
    Runs (plain e) p s a t := by
  induction p generalizing s with
  | done => cases ok; exact .done
  | blocked => cases ok
  | read f ih => exact .read (ih s ok)
  | write u p ih => exact .write (ih ok)
  | request q f ih =>
    rw [run] at ok
    cases issued : op q s with
    | none => rw [issued] at ok; cases ok
    | some pair =>
      obtain ⟨r,u⟩ := pair
      rw [issued] at ok
      exact .request trivial (sub _ _ _ _ issued) (ih r ok)

end JsProof.JSCert.Registered.RequestLayer
