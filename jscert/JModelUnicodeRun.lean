import JModelUnicodeEnv
import Test262UnicodeScript
import FlowLinearGuard
import FlowClassLinearGuard

/-!
Initialize global variables by their exact UTF-16 names. Assertions
and conditional throws read back the current global environment.
Assertions do not patch the stored value to the expected one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.BindingCommands
open Test262 Test262.Unicode.Read
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u : Objects.TopLevel.Env} {xs ys : List Unicode.Read.Command}
  {x : Text} {n : Nat} {strict : Bool} {src input : String}

def read (strict : Bool) (x : Text) (n : Nat) : Code Objects.TopLevel.Env Unit :=
  .read fun h => fetch (h.read (.script strict) (.string x)) fun v =>
    require (v = Unicode.Read.value n) (.done ())

def step (strict : Bool) : Unicode.Read.Command → Code Objects.TopLevel.Env Unit
  | .declare _ none => .done ()
  | .declare x (some n) => .read fun h =>
      fetch (h.assign (.script strict) (.string x) (Unicode.Read.value n)) fun t => .write t (.done ())
  | .same x n | .unlessEqual x n => read strict x n

theorem observed : Runs machine (read strict x n) s () t ↔
    s.read (.script strict) (.string x) = some (Unicode.Read.value n) ∧ s = t := by
  rw [read,Runs.read_iff,fetching]
  constructor
  · rintro ⟨_,get,ok⟩
    obtain ⟨rfl,done⟩ := require_iff.mp ok
    exact ⟨get,(Runs.done_iff.mp done).2⟩
  · rintro ⟨get,rfl⟩
    exact ⟨_,get,require_iff.mpr ⟨rfl,.done⟩⟩

theorem assigned : Runs machine (step strict (.declare x (some n))) s () t ↔
    s.assign (.script strict) (.string x) (Unicode.Read.value n) = some t := by
  rw [step,Runs.read_iff,fetching]
  constructor
  · rintro ⟨_,set,done⟩
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
    exact set
  · exact fun set => ⟨_,set,.write .done⟩

theorem body :
    Runs machine (Flow.Series.compile (step strict) xs) s () t ↔
    Unicode.Read.Trace strict s xs t := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil => cases Flow.Series.empty.mp ok; exact .done
    | cons cmd xs ih =>
      obtain ⟨u,one,tail⟩ := Flow.Series.cons.mp ok
      cases cmd with
      | declare x init =>
        cases init with
        | none => cases (Runs.done_iff.mp one).2; exact .noInit (ih tail)
        | some n => exact .init (assigned.mp one) (ih tail)
      | same =>
        obtain ⟨get,rfl⟩ := observed.mp one
        exact .same get (ih tail)
      | unlessEqual =>
        obtain ⟨get,rfl⟩ := observed.mp one
        exact .skip get (ih tail)
  · intro ok
    induction ok with
    | done => exact .done
    | noInit _ ih => exact Flow.Series.cons.mpr ⟨_,.done,ih⟩
    | init set _ ih => exact Flow.Series.cons.mpr ⟨_,assigned.mpr set,ih⟩
    | same get _ ih | skip get _ ih => exact Flow.Series.cons.mpr ⟨_,observed.mpr ⟨get,rfl⟩,ih⟩

theorem split :
    Unicode.Read.Trace strict s (xs ++ ys) t ↔
      ∃ mid, Unicode.Read.Trace strict s xs mid ∧ Unicode.Read.Trace strict mid ys t := by
  rw [← body,Flow.Series.append]
  exact exists_congr fun _ => and_congr body body

end JsProof.JSCert.Registered.BindingCommands
