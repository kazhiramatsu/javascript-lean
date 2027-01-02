import FlowWithEvalProbe
import FlowTryFlowRun

/-!
The recovery block is entered only on TypeError, in the exact heap
returned by the nested operation. Its assignment precedes every
subsequent assertion. A blocked operation is never a caught error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open Objects.Compound
open WithEnvironment (Action)
open GeneratorMeta (V key num str flag)
open WithEval (globalScope environment)
open WithEval (Store Atom Item Update Access Probe Check Recovery scope)
variable {h t u : Store} {v : V} {op : Update} {p : WithEval.Program}

open TryFlowComposition (protect protect_eq Block)

def attempt (r : Recovery) : Block Store V :=
  (evaluate (.nested r.which)).bind fun
    | .typeError => .done (.thrown WithEval.typeErrorValue)
    | _ => .blocked "expected TypeError"

theorem attempt_eq (r h) : effect (attempt r) h = WithEval.attempt r h := by
  rw [attempt,sequence,evaluate_eq,WithEval.attempt]
  apply continue_eq;rintro ⟨out,t⟩;cases out <;> rfl

def handler (n : Nat) (_ : V) : Block Store V :=
  (assign (scope "x") [globalScope] globalScope (.done (num n))).bind fun _ =>
    .done (.normal none)

theorem handler_eq (n x h) : effect (handler n x) h = WithEval.capture n x h := by
  rw [handler,sequence,assign_eq (f := fun t => some (num n,t)) (fun _ => rfl),WithEval.capture]
  rfl

def recover : Option Recovery → Code Store Unit
  | none => .done ()
  | some r => (protect .undef (attempt r) (some (handler r.assigned)) none).bind fun
      | .normal _ => .done ()
      | _ => .blocked "recovery did not finish normally"

theorem recover_eq (r h) : store (recover r) h = WithEval.recover r h := by
  cases r with
  | none => rfl
  | some r =>
    rw [recover,store_bind,protect_eq (a := WithEval.attempt r)
      (k := some (handler r.assigned)) (f := none)
      (c := some (WithEval.capture r.assigned)) (d := none) (attempt_eq r)
      (handler_eq r.assigned) trivial,WithEval.recover]
    apply continue_eq;rintro ⟨out,t⟩;cases out <;> rfl

theorem recover_iff {r} : Trace (recover r) h () t ↔ WithEval.Recovered r h t := by
  rw [Trace,store_trace,recover_eq,WithEval.recover_iff]

def testOne (q : Check) : Code Store Unit :=
  (evaluate q.path).bind fun
    | .normal x => require (GeneratorMeta.strict x q.expected.value = q.same) (.done ())
    | _ => .blocked "abrupt observation"

theorem testOne_eq (q h) : store (testOne q) h = WithEval.checkOne q h := by
  rw [testOne,store_bind,evaluate_eq,WithEval.checkOne]
  apply continue_eq;rintro ⟨out,t⟩
  cases out with
  | normal x => exact store_require ..
  | _ => rfl

def checks : List Check → Code Store Unit
  | [] => .done ()
  | q::qs => (testOne q).bind fun _ => checks qs

theorem checks_eq (qs h) : store (checks qs) h = WithEval.checks qs h := by
  induction qs generalizing h with
  | nil => rfl
  | cons q qs ih =>
    rw [checks,store_then,testOne_eq,WithEval.checks]
    exact continue_eq ih

theorem checks_iff {qs} : Trace (checks qs) h () t ↔ WithEval.Checked qs h t := by
  rw [Trace,store_trace,checks_eq,WithEval.checks_iff]

theorem append {xs ys} : Trace (checks (xs ++ ys)) h () t ↔
    ∃ u, Trace (checks xs) h () u ∧ Trace (checks ys) u () t := by
  induction xs generalizing h with
  | nil =>
    rw [List.nil_append,checks]
    constructor
    · intro ok;exact ⟨h,done_iff.mpr ⟨rfl,rfl⟩,ok⟩
    · rintro ⟨u,done,rest⟩;exact (done_iff.mp done).2.symm ▸ rest
  | cons q qs ih =>
    rw [List.cons_append,checks,checks,then_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      obtain ⟨w,left,right⟩ := ih.mp tail
      exact ⟨w,then_iff.mpr ⟨u,first,left⟩,right⟩
    · rintro ⟨w,left,right⟩
      obtain ⟨u,first,mid⟩ := then_iff.mp left
      exact ⟨u,first,ih.mpr ⟨w,mid,right⟩⟩

end JsProof.Test262.WithEvalComposition
