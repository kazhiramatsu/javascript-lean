import FlowForOfGenerator
import Test262ForOfValuesNested

/-!
The generator records the value and uses the prior counter to compute
the completion. Each nested iteration starts a new inner cursor before
recording its row. The outer cursor and log remain private to the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfValuesComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final Cursor Client Text)
open ForOf.Sequence (Log incremented finish ready Row afterInner reset)
open ForOfComposition (Actions Models generator generator_model Acts BodyCode Execution)
variable {A : Type} {xs ys : List Scalar}

def record (event : A) (carry : Nat → Scalar) : Code (Log A) Exit :=
  .read fun s => .write {s with events := s.events ++ [event]} <|
    .read fun t => .write {t with count := t.count+1} (.done (.normal (some (carry s.count))))

def log (mark : Scalar → A) (carry : Nat → Scalar) : BodyCode (Log A) :=
  fun v _ => record (mark v) carry

theorem acts (mark : Scalar → A) (carry : Nat → Scalar) :
    Acts (log mark carry) (ForOf.Sequence.observe mark carry) :=
  fun _ _ _ => rfl

theorem visits (mark : Scalar → A) (carry : Nat → Scalar) (xs : List Scalar)
    (opened : Bool) (s : Log A) (v : Scalar) :
    Execution (generator (log mark carry)) [] (xs.length+1) v ⟨ready opened xs,s⟩
      (finish mark carry s v xs) :=
  (ForOfComposition.execution_iff (generator_model (acts _ _))).mpr (ForOf.Sequence.visits ..)

def generate (body : BodyCode (Log A)) (xs : List Scalar) : Query.Op (List A) :=
  (ForOfComposition.run body ⟨xs,none,false⟩ {}).bind fun result =>
    .done result.state.localState.events

theorem generated {body : BodyCode (Log A)} {mark : Scalar → A} {carry : Nat → Scalar}
    (ok : Acts body (ForOf.Sequence.observe mark carry)) (xs : List Scalar) :
    Query.eval (generate body xs) = some (xs.map mark) := by
  rw [generate,Query.bind,ForOfComposition.run_eq ok]
  change (ForOf.Sequence.execute mark carry xs >>= _) = _
  rw [ForOf.Sequence.execute_exact];rfl

def ordinary (xs : List Scalar) := generate (log id incremented) xs

theorem ordinary_eq (xs : List Scalar) : Query.eval (ordinary xs) = some xs := by
  rw [ordinary,generated (acts _ _),ForOf.Sequence.unchanged]

def inner (ys : List Scalar) : BodyCode (Log Row) :=
  fun x _ => (isolate () (ordinary ys)).bind fun r => record ⟨x,some r.1⟩ afterInner

theorem inner_acts (ys : List Scalar) :
    Acts (inner ys) (ForOf.Sequence.observe (reset ys) afterInner) := by
  intro x cursor prior
  rw [inner,sequence,isolate_eq,Query.result,ordinary_eq]
  rw [ForOf.Sequence.observe,reset,ForOf.Sequence.ordinary_exact]
  rfl

def grid (xs ys : List Scalar) := generate (inner ys) xs

theorem grid_eq (xs ys : List Scalar) : Query.eval (grid xs ys) = ForOf.Sequence.grid xs ys := by
  rw [grid,generated (inner_acts ys),ForOf.Sequence.rows]

theorem restarted (ys : List Scalar) (x : Scalar) (prior : Log Row) (cursor : Cursor) :
    Trace (ordinary ys) () ys () ∧
    Trace (inner ys x cursor) prior (.normal (some .undef)) (prior.push ⟨x,some ys⟩) :=
  ⟨Query.trace.mpr (ordinary_eq ys),by
    rw [Trace,trace_iff,inner_acts ys x cursor,ForOf.Sequence.observe,reset,ForOf.Sequence.ordinary_exact]
    rfl⟩

end JsProof.Test262.ForOfValuesComposition
