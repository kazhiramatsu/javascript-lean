import FlowForOfAssignSetter

/-!
The success path takes a second pull and never calls return.
A setter throw prevents the first body visit, propagates after closing
the pending inner iterator, and survives every outer return result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfAssignComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf (Scalar Exit Final ReturnResult)
open ForOf.Target (Atom Field receiver reason accessor calls world key Single)
open ForOfComposition (Execution Models Actions Closing Implements)
variable {s t : World} {x : Scalar} {lhs : Lhs} {b : Bool} {v : Atom}
open ForOf.Target (Event prepare failed exception answer)
variable {reply : ReturnResult} {r : Final World}

def single (lhs : Lhs) (x : Scalar) (count : Bool) : Actions Single where
  pull := .read fun s => if s.pulled then .done .done
    else .write {s with pulled := true} (.done (.item x))
  body v := (isolate () (assign lhs (.primitive v.datum))).bind fun pair =>
    .read fun s =>
      .write {s with result := some pair.1,visits := s.visits+1}
        (.done (if count then .normal (some (.num (s.visits+1))) else ForOf.blank))
  cleanup := ⟨.done .absent,.done .primitive⟩

theorem single_model (lhs : Lhs) (x : Scalar) (count : Bool) :
    Models (single lhs x count) (ForOf.Target.single lhs x count) := by
  constructor
  · intro s
    dsimp only [single,effect,ForOf.Target.single]
    cases s.pulled <;> rfl
  · intro v s
    dsimp only [single,ForOf.Target.single]
    rw [sequence,isolate_eq,Query.result,assigned,ForOf.Target.assigned];rfl
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

def outer (result : ReturnResult) : Closing World where
  get := (event .outerGetReturn).bind fun _ => .done .callable
  call := (event .outerCallReturn).bind fun _ => .read fun s =>
    .write {s with returns := s.returns+1} (.done result)

def body (b : Bool) (x : Scalar) : Code World Exit :=
  (head b x).bind fun
    | .normal _ => .read fun s =>
      .write {s with visits := s.visits+1} (.done (.normal (some (.num (s.visits+1)))))
    | other => .done other

def engine (b : Bool) (x : Scalar) (reply : ReturnResult) : Actions World where
  pull := (event .outerNext).bind fun _ => .done (.item x)
  body := body b
  cleanup := outer reply

theorem model (b : Bool) (x : Scalar) (reply : ReturnResult) :
    Models (engine b x reply) (ForOf.Target.engine b x reply) := by
  constructor
  · intro s; rfl
  · intro v s
    dsimp only [engine,body,ForOf.Target.engine]
    rw [sequence,head_eq]
    cases b <;> rfl
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem close_order (b : Bool) (x : Scalar) (reply : ReturnResult) (s : World)
    (prior : Scalar) :
    Execution (engine b x reply) [] 1 prior s (answer b x s) :=
  (ForOfComposition.execution_iff (model ..)).mpr (ForOf.Target.close_order ..)

theorem preserved {n : Nat} {prior : Scalar} (ran : Execution (engine b x reply) [] n prior s r) :
    n = 1 ∧ r.exit = exception ∧ r.state.visits = s.visits ∧
      r.state.returns = s.returns+1 ∧ r.state.trace = s.trace ++ ForOf.Target.log b x :=
  ForOf.Target.retained ((ForOfComposition.execution_iff (model ..)).mp ran)

end JsProof.Test262.ForOfAssignComposition
