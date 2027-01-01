import FlowComponent
import FlowLinear

/-!
Lift ordinary reads and writes through a state projection. The full
result includes untouched surrounding fields and the exact final state
of the embedded computation. Failure is preserved in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

abbrev Projection (S W : Type) := Component S Empty Empty W Empty Empty

variable {S W A B : Type} (l : Projection S W)

def projection (view : W → S) (put : W → S → W)
    (readBack : ∀ w s, view (put w s) = s)
    (same : ∀ w, put w (view w) = w)
    (last : ∀ w s t, put (put w s) t = put w t) : Projection S W where
  view := view
  put := put
  read_put := readBack
  put_read := same
  last := last
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

theorem lift_eq (f : A → B) (x : Code S A) (w : W) :
    effect (l.lift f x) w =
      (effect x (l.view w)).map (fun result => (f result.1,l.put w result.2)) := by
  induction x generalizing w with
  | done a =>
    change some (f a,w) = some (f a,l.put w (l.view w))
    rw [l.put_read]
  | blocked => rfl
  | read k ih => exact ih (l.view w) w
  | write s next ih =>
    rw [Component.lift,effect,effect,ih,l.read_put,effect]
    rcases effect next s with _|⟨a,t⟩
    · rfl
    · change some (f a,l.put (l.put w s) t) = _
      rw [l.last]
      rfl
  | request q _ => nomatch q

theorem lift_iff {x : Code S A} {w z : W} {a : A} :
    Runs machine (l.lift id x) w a z ↔
      Runs machine x (l.view w) a (l.view z) ∧ l.put w (l.view z) = z :=
  Component.Fits.runs_iff (l := l) ⟨fun q => (nomatch q),fun q => nomatch q⟩

theorem lift_trace {x : Code S A} {w z : W} {a : A} :
    VM.Trace expansion (VM.start (l.lift id x) w) (VM.start (.done a) z) ↔
    VM.Trace expansion (VM.start x (l.view w)) (VM.start (.done a) (l.view z)) ∧
      l.put w (l.view z) = z := by
  rw [VM.execution_iff,VM.execution_iff]
  exact lift_iff l

end JsProof.Flow.Linear
