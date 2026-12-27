import Test262ForOfAssignObject

/-!
A setter failure precedes the loop body. A nested array assignment
closes the unfinished inner record first. The outer return increments
its counter and returns undefined. The pending throw has precedence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
def inner : Cleanup State :=
  ⟨fun s => (.absent,s.emit .innerGetReturn),fun s => (.primitive,s)⟩

def returned (s : State) : State :=
  { s.emit .outerCallReturn with returns := s.returns+1 }

def outer (result : ReturnResult) : Cleanup State :=
  ⟨fun s => (.callable,s.emit .outerGetReturn),fun s => (result,returned s)⟩

def exception := Exit.raised (.test none)

def prepare (nested : Bool) (s : State) :=
  if nested then ((s.emit .innerIterator).emit .resolveAttr).emit .innerNext
  else s.emit .resolveAttr

def failed (x : Scalar) (s : State) :=
  s.emit (.setter 2 receiver [.primitive x.datum])

def headPut (nested : Bool) (x : Scalar) (s : State) :=
  let t := failed x (prepare nested s)
  if nested then inner.close exception t else (exception,t)

theorem actual_assignment (nested : Bool) (x : Scalar) (s : State) :
    put accessor (key "attr") (.primitive x.datum) (prepare nested s) =
      some (.throwValue reason,world accessor (failed x (prepare nested s))) ∧
    (headPut nested x s).1 = exception ∧ (headPut nested x s).2.visits = s.visits := by
  refine ⟨setter_eval ..,?_⟩
  cases nested <;> exact ⟨rfl,rfl⟩

def body (out : Exit × State) : Exit × State :=
  match out with
  | (.normal _,s) => (.normal (some (.num (s.visits+1))),{ s with visits := s.visits+1 })
  | abrupt => abrupt

/-- In the pattern branch the outer result holds [value]. The
payload passed here is its unique scalar, while prepare retains the
separate acquisition and step of the array iterator. -/
def engine (nested : Bool) (value : Scalar) (reply : ReturnResult) : Engine State :=
  { pull := fun s => (.item value,s.emit .outerNext)
    body := fun x s => body (headPut nested x s)
    cleanup := outer reply }

def log (nested : Bool) (x : Scalar) :=
  let set := Event.setter 2 receiver [.primitive x.datum]
  if nested then
    [Event.outerNext,.innerIterator,.resolveAttr,.innerNext,set,.innerGetReturn,
      .outerGetReturn,.outerCallReturn]
  else [Event.outerNext,.resolveAttr,set,.outerGetReturn,.outerCallReturn]

def answer (nested : Bool) (x : Scalar) (s : State) : Final State :=
  ⟨.closed exception,exception,{s with trace := s.trace ++ log nested x,returns := s.returns+1}⟩

def afterSetter (nested : Bool) (x : Scalar) (s : State) : Final State :=
  ⟨.closed exception,exception,returned ((headPut nested x (s.emit .outerNext)).2.emit .outerGetReturn)⟩

theorem recorded (nested x s) : afterSetter nested x s = answer nested x s := by
  cases nested <;> simp only [afterSetter,headPut,prepare,failed,State.emit,
    returned,inner,Cleanup.close,answer,log,List.append_assoc,List.cons_append,
    List.nil_append,Bool.false_eq_true,ite_true,ite_false]

theorem close_order (nested x reply s prior) :
    Execution (engine nested x reply) [] 1 prior s (answer nested x s) := by
  rw [← recorded]
  cases nested <;> cases reply <;> exact .halt rfl

def failure (nested : Bool) (x : Scalar) :=
  pump (engine nested x .primitive) [] 1 .undef {}

theorem failure_exact (nested x) :
    failure nested x = some (answer nested x {}) :=
  (close_order nested x .primitive {} .undef).replay (Nat.le_refl _)

theorem retained {nested x reply s prior n r}
    (h : Execution (engine nested x reply) [] n prior s r) :
    n = 1 ∧ r.exit = exception ∧ r.state.visits = s.visits ∧
      r.state.returns = s.returns+1 ∧ r.state.trace = s.trace ++ log nested x := by
  obtain ⟨steps,same⟩ := h.unique (close_order nested x reply s prior)
  subst r
  exact ⟨steps,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ForOf.Target
