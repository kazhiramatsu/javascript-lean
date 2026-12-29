import Test262IteratorCrossBrandCall

/-! Each assertion inspects a fresh abrupt completion. Only a receiver
expression in an argument position can allocate another generator.
No successful resumption or generator body is silently simulated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorCrossBrand
open Objects Iteration.CrossBrand
open IteratorTrace (Memory)
open GeneratorMeta (guarded)

structure Assertion where
  field : Method
  typeError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  input : List Nat
  owner : Brand
  assertions : List Assertion
  deriving Repr, Lean.ToExpr

def exception : Failure → Objects.Completion Unit
  | .wrongBrand | .missingUnderlying | .undefinedBase => .typeError

theorem type_error (cause : Failure) : exception cause = .typeError := by
  cases cause <;> rfl

def run (b : Brand) (x : Argument) : List Assertion → Memory → Option Memory
  | [],h => some h
  | q :: rest,h => do
    let (err,t) ← attempt h b x q.field
    guard (q.typeError && decide (exception err = .typeError))
    run b x rest t

inductive Observed (b : Brand) (x : Argument) :
    List Assertion → Memory → Memory → Prop where
  | nil : Observed b x [] h h
  | cons {q : Assertion} {h t u rest err} :
      Failed h b x q.field err t → exception err = .typeError → q.typeError = true →
      Observed b x rest t u → Observed b x (q::rest) h u

theorem observed {h t b x qs} (ok : run b x qs h = some t) : Observed b x qs h t := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨⟨cause,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
    exact .cons (failed hit) (type_error _) (Bool.and_eq_true_iff.mp (guarded test)).1 (ih done)

def execute (p : Program) : Option Memory := do
  guard protoBinding
  let (x,t) ← setup p.input p.owner
  run p.owner x p.assertions t

def check (p : Program) := (execute p).isSome

def Verified (p : Program) := Bound ∧ ∃ x t u, Ready p.input p.owner x t ∧
  Observed p.owner x p.assertions t u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : execute p with
  | none => rw [ran] at ok; cases ok
  | some u =>
    unfold execute at ran
    obtain ⟨_,binding,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨⟨x,t⟩,start,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨get_prototype_binding (guarded binding),x,t,u,ready start,observed done⟩

end JsProof.Test262.IteratorCrossBrand
