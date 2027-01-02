import FlowForOfAssignPut
import FlowForOfArrayWalk
import Test262ForOfAssignClose

/-!
Destructuring creates a singleton, acquires its iterator, resolves the
property reference and only then pulls the first value. The same throwing
setter handles both paths and its changed heap is retained even though
assignment fails.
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

def event (e : Event) : Code World Unit :=
  .read fun s => .write (s.emit e) (.done ())

def unpack (o : Objects.Object) : Code World Atom :=
  (event .innerIterator).bind fun _ =>
    (event .resolveAttr).bind fun _ =>
    (event .innerNext).bind fun _ =>
    (isolate (ForOf.Sparse.realm o) (AnnexIteration.pull .direct o 0)).bind fun
      | (.value u,_) => .done u
      | _ => .blocked "missing singleton element"

def operand (nested : Bool) (v : Atom) : Code World Atom :=
  if nested then
    (SparseArray.literal (some 1) [some v]).bind unpack
  else (event .resolveAttr).bind fun _ => .done v

theorem operand_eq (b : Bool) (v : Atom) (s : World) :
    effect (operand b v) s = some (v,prepare b s) := by
  cases b with
  | false => rfl
  | true =>
    obtain ⟨o,lit,_⟩ := ForOf.Target.singleton v
    obtain ⟨next,_⟩ :=
      ForOf.Sparse.literal_step (i := 0) lit (Nat.zero_lt_succ _) (by change 1 ≤ Objects.Arrays.maxLength;decide) .direct
    have got : effect (AnnexIteration.pull .direct o 0) (ForOf.Sparse.realm o) =
        some (.value v,ForOf.Sparse.realm o) := trace_iff.mp (AnnexIteration.pull_iff.mpr next)
    rw [operand,ite_eq_left rfl,sequence,SparseArray.literal_eq,lit]
    dsimp only [Option.map,Bind.bind,Option.bind,unpack,event,Flow.Plan.bind,effect]
    rw [sequence,isolate_eq,got];rfl

theorem setter (s : World) (v : Atom) :
    Trace (put (key "attr") v) (world accessor s) (.throwValue reason)
      (world accessor (s.emit (.setter 2 receiver [v]))) :=
  put_iff.mpr (ForOf.Target.setter_effect ..)

def invoke (v : Atom) : Code World Exit :=
  .read fun s =>
    (isolate (world accessor s) (put (key "attr") v)).bind fun result =>
      .write result.2.extra (match result.1 with
        | .throwValue e => require (e = reason) (.done exception)
        | .normal true => .done ForOf.blank
        | _ => .blocked "unexpected Put outcome")

theorem invoke_eq (x : Scalar) (s : World) :
    effect (invoke (.primitive x.datum)) s = some (exception,failed x s) := by
  rw [invoke,effect,sequence,isolate_eq,trace_iff.mp (setter ..)]
  rfl

def inner : Closing World :=
  ⟨(event .innerGetReturn).bind fun _ => .done .absent,.done .primitive⟩

theorem inner_model : Implements inner ForOf.Target.inner := ⟨fun _ => rfl,fun _ => rfl⟩

def head (b : Bool) (x : Scalar) : Code World Exit :=
  (operand b (.primitive x.datum)).bind fun v =>
    (invoke v).bind fun result =>
      if b then ForOfComposition.close inner result else .done result

theorem head_eq (b : Bool) (x : Scalar) (s : World) :
    effect (head b x) s = some (ForOf.Target.headPut b x s) := by
  rw [head,sequence,operand_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,invoke_eq]
  cases b with
  | false => rfl
  | true => exact ForOfComposition.close_eq inner_model _ _

end JsProof.Test262.ForOfAssignComposition
