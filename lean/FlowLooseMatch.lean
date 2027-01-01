import FlowLoosePlan

/-!
Each comparison path either returns immediately, compares two primitives,
or composes one user-defined conversion with one primitive comparison.
The hypotheses need only cover a hook that the operator actually calls.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Loose
open Proxy (Agrees lift)
open Objects (Outcome)
open Objects.Conversion (Operations IsPrimitive)
open Objects.Conversion.Exotic (Converts)
variable {sys : Machine} {m : Module} {op : Operations Slots} {sym : Nat}
  {s t : World} {r : Reply} {invert : Bool} {x y : Val}

def finalStep (invert : Bool) (x y : Val) (h : Heap) : Option (Outcome Slots Val) :=
  (comparePrimitive x y).map fun b => (.normal (flag (b != invert)),h)

def computation (op : Operations Slots) (sym : Nat) (h : Heap)
    (invert : Bool) : Route → Option (Outcome Slots Val)
  | .known b => some (.normal (flag (b != invert)),h)
  | .left i y =>
    (Objects.Conversion.Exotic.run op sym h none (.object i)).bind fun out =>
      out.bind fun a u => finalStep invert a y u
  | .right x j =>
    (Objects.Conversion.Exotic.run op sym h none (.object j)).bind fun out =>
      out.bind fun b u => finalStep invert x b u
  | .finish x y => finalStep invert x y h

def Ready (sys : Machine) (m : Module) (op : Operations Slots) (sym : Nat)
    (s : World) : Route → Prop
  | .left i _ | .right _ i => SourceConversion.Ready sys m op sym s none (.object i)
  | _ => True

def Admitted : Route → Prop
  | .known _ => True
  | .left _ v | .right v _ => IsPrimitive v
  | .finish a b => IsPrimitive a ∧ IsPrimitive b

theorem admitted (x y : Val) : Admitted (route x y) := by
  cases x with
  | object i =>
    cases y with
    | primitive d => cases d <;> trivial
    | _ => trivial
  | primitive d =>
    cases d <;> cases y <;> first | exact ⟨trivial,trivial⟩ | trivial
  | symbol =>
    cases y <;> first | exact ⟨trivial,trivial⟩ | trivial

theorem finish_agrees (first : IsPrimitive x) (second : IsPrimitive y) :
    Agrees sys (finish invert x y) s (finalStep invert x y s.heap) := by
  have immediate_eq : immediate x y = comparePrimitive x y := by
    cases x with
    | primitive d => cases d <;> cases y <;> first | rfl | contradiction
    | _ => cases y <;> first | rfl | contradiction
  rw [finish,result,immediate_eq,finalStep]
  cases comparePrimitive x y with
  | none => exact Agrees.stops _
  | some => exact Runs.done

theorem plan_agrees {path : Route} (ok : Admitted path)
    (ready : Ready sys m op sym s path) :
    Agrees sys (plan m invert path) s (computation op sym s.heap invert path) := by
  cases path with
  | known => exact Runs.done
  | finish => exact finish_agrees ok.1 ok.2
  | left i v =>
    rw [plan,computation]
    rw [Ready] at ready
    apply Agrees.chain (SourceConversion.agrees ready)
    intro a u hit
    exact finish_agrees (Converts.primitive (Objects.Conversion.Exotic.run_iff.mp hit)) ok
  | right v i =>
    rw [plan,computation]
    rw [Ready] at ready
    apply Agrees.chain (SourceConversion.agrees ready)
    intro a u hit
    exact finish_agrees ok (Converts.primitive (Objects.Conversion.Exotic.run_iff.mp hit))

theorem agrees (ready : Ready sys m op sym s (route x y)) :
    Agrees sys (SourceConversion.binaryOp m (.loose invert) x y) s
      (computation op sym s.heap invert (route x y)) := by
  rw [schedule]
  exact plan_agrees (admitted _ _) ready

theorem comparison_iff (ready : Ready sys m op sym s (route x y)) :
    Runs sys (SourceConversion.binaryOp m (.loose invert) x y) s r t ↔
      ∃ c h, computation op sym s.heap invert (route x y) = some (c,h) ∧
        r = lift c ∧ t = {s with heap := h} :=
  (agrees ready).iff

end JsProof.Flow.Loose
