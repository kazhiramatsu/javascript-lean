import FlowForOfGenerator
import Test262ForOfResizeIteration

/-!
A pull obtains the current view length on every attempt. An invalid
fixed view throws. A shorter live view can finish normally. Appending
the current element precedes the scheduled size change and records
that the request has fired.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
abbrev World := ForOf.Resize.State
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}

def pull (p : Scenario) (e : Element) : Code World Pull :=
  .read fun s => match (p.record e s.bytes).length with
    | none => .done (.failed .typeError)
    | some len => if s.index < len then .done (.item (.num (s.current p))) else .done .done

theorem pull_eq (p : Scenario) (e : Element) (s : World) :
    effect (pull p e) s = some (ForOf.Resize.pull p e s) := by
  rw [pull,effect,ForOf.Resize.pull,ForOf.Resize.State.bound]
  cases (p.record e s.bytes).length with
  | none => rfl
  | some len =>
    dsimp only
    by_cases inside : s.index < len
    · rw [ite_eq_left inside,ite_eq_left inside];rfl
    · rw [ite_eq_right inside,ite_eq_right inside];rfl

def record (p : Scenario) (e : Element) (x : Nat) : Code World Exit :=
  .read fun s =>
    .write {s with values := s.values ++ [x],index := s.index+1} <|
    .read fun u =>
      .write {u with
        bytes := if due p s then p.after e else u.bytes
        changed := u.changed || due p s} (.done (.normal (some (completion p s))))

def body (p : Scenario) (e : Element) : Scalar → Code World Exit
  | .num x => record p e x
  | _ => .done (.raised .typeError)

def machine (p : Scenario) (e : Element) : Actions World :=
  ⟨pull p e,body p e,⟨.done .absent,.done (.thrown .typeError)⟩⟩

theorem model (p : Scenario) (e : Element) :
    Models (machine p e) (ForOf.Resize.engine p e) := by
  refine ⟨pull_eq p e,?_,⟨fun _ => rfl,fun _ => rfl⟩⟩
  intro x s
  cases x <;> rfl

def evaluate (p : Scenario) (e : Element) : Query.Op (Final World) :=
  insist (!(p.record e (10*e.bytes)).outOfBounds) <|
    insist (decide (p.after e ≤ 20*e.bytes)) (execute (machine p e) [] 21 .undef (ForOf.Resize.start e))

theorem evaluate_eq (p : Scenario) (e : Element) :
    Query.eval (evaluate p e) = ForOf.Resize.evaluate p e := by
  rw [evaluate,ForOf.Resize.evaluate,ForOf.Resize.valid]
  cases (p.record e (10*e.bytes)).outOfBounds <;>
    cases decide (p.after e ≤ 20*e.bytes) <;> first | rfl | exact execute_eq (model ..) ..

theorem oob (bad : s.bound p e = none) :
    Trace (pull p e) s (.failed .typeError) s := by
  rw [Trace,trace_iff,pull_eq,ForOf.Resize.pull,bad]

theorem exhausted {len : Nat} (ok : s.bound p e = some len) (ended : len ≤ s.index) :
    Trace (pull p e) s .done s := by
  rw [Trace,trace_iff,pull_eq,ForOf.Resize.pull,ok]
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge ended)]

end JsProof.Test262.ForOfResizeComposition
