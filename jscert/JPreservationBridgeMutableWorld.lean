import JPreservationBridgeMutableSyntax

/-!
The modern model records the declaration probe, assignment and test.
A previously reserved name is not installed a second time. The read
after the update and the external environment are separate observations.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


def Counter.ready (p : Counter) (s : Completions.State) : Completions.State :=
  match Completions.lookup p.name s.env with
  | some _ => s
  | none =>
    {s with env := (p.name,.data .undef) :: s.env,log := s.log ++ [.reserve p.name (.data .undef)]}

def Counter.first (p : Counter) (s : Completions.State) :=
  (p.ready s).install p.name (.data (.bool p.enter))

def Counter.last (p : Counter) (s : Completions.State) :=
  if p.enter then ((p.first s).emit (.test true)).install p.name (.data (.bool false))
  else p.first s

def Counter.resultState (p : Counter) (s : Completions.State) := (p.last s).emit (.test false)

def Counter.events (p : Counter) : List Event :=
  [.reserve p.name (.data .undef),.write p.name (.data (.bool p.enter))] ++
    (if p.enter then [.test true,.write p.name (.data (.bool false))] else []) ++ [.test false]

theorem Counter.reserve (p : Counter) (s : Completions.State) :
    Completions.Flow.prepare s [p.name] = some (p.ready s) ∧
    (Completions.lookup p.name (p.ready s).env).isSome = true := by
  rw [Completions.Flow.prepare,Completions.State.reserve,ready]
  cases found : Completions.lookup p.name s.env with
  | some val => exact ⟨rfl,by rw [found]; rfl⟩
  | none =>
    refine ⟨rfl,?_⟩
    change (Completions.lookup p.name ((p.name,.data .undef) :: s.env)).isSome = true
    rw [Completions.lookup,ite_eq_left rfl]
    rfl

theorem Counter.setup (p : Counter) (s : Completions.State) :
    (p.ready s).write p.name (.bool p.enter) = some (p.first s) := by
  rw [Completions.State.write,(p.reserve s).2]
  rfl

theorem Counter.last_read (p : Counter) (s : Completions.State) : (p.last s).read p.name = some (.bool false) := by
  rw [last]
  split
  · rw [Completions.State.read,Completions.installed]
  · next notEntered =>
      rw [Completions.State.read,first,Completions.installed,Bool.eq_false_iff.mpr notEntered]

theorem Counter.final_read (p : Counter) (s : Completions.State) :
    (p.resultState s).read p.name = some (.bool false) := p.last_read s

theorem Counter.log (p : Counter) (w : World) :
    (p.resultState (w.enter true false)).log = p.events := by
  have isolated := (Completions.isolated_iff true false).mpr (.inl rfl)
  unfold resultState last events first ready
  rw [Completions.World.enter,isolated]
  split <;> rfl

theorem Counter.unrelated (p : Counter) (s : Completions.State) {name : String} (other : p.name ≠ name) :
    Completions.lookup name (p.resultState s).env = Completions.lookup name s.env := by
  have ready : Completions.lookup name (p.ready s).env = Completions.lookup name s.env := by
    unfold Counter.ready
    split
    · rfl
    · change Completions.lookup name ((p.name,.data .undef) :: s.env) = _
      rw [Completions.lookup,ite_eq_right other]
  have first : Completions.lookup name (p.first s).env = Completions.lookup name s.env :=
    (Completions.other_name _ _ other).trans ready
  change Completions.lookup name (p.last s).env = _
  unfold last
  split
  · exact (Completions.other_name _ _ other).trans first
  · exact first

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
