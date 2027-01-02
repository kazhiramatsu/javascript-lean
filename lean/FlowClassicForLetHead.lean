import FlowClassicForCountPattern
import FlowClassicForDeepBindings
import Test262ClassicForLetEffects

/-!
In sloppy mode an expression headed by let may read a binding, write
it or access the own data descriptor of a freshly built singleton.
After evaluating the head a break exits without an update expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer globals)
open ClassicForLet (Head Block next endOf)
open ClassicForDeep (Cell)
open ClassicForDeepComposition (put put_iff)
variable {s t : Scalar} {e : Head} {b : Block} {bs cs : List Block}


open ForOf.Sparse (realm receiver calls)

def assign (v : Scalar) : Code Scalar Unit :=
  .read fun old => (isolate (Cell.own false old) (put false v)).bind fun
    | (_, .own _ value) => .write value (.done ())
    | _ => .blocked "write lost the binding"

theorem assign_eq (v s : Scalar) : effect (assign v) s = some ((),v) := rfl

def head : Head → Code Scalar Unit
  | .assign v => assign v
  | .identifier => .read fun old =>
    let saved := ForOf.Lexical.Memory.mk (.initialized (.primitive old.datum)) []
    (isolate saved (LexicalMemory.load globals)).bind fun
      | (.normal _,_) => .done ()
      | _ => .blocked "unbound let"
  | .member => .read fun old =>
    (SparseArray.literal (some 1) [some (.primitive old.datum)]).bind fun o =>
    (isolate (realm o) (AnnexIteration.read calls 0 (Objects.Assign.indexKey 0) receiver 3)).bind fun
      | (.normal _,_) => .done ()
      | _ => .blocked "abrupt let[0]"

theorem head_eq (e : Head) (s : Scalar) :
    effect (head e) s = some ((),ClassicForLet.next s e) := by
  cases e with
  | identifier | assign => rfl
  | member =>
    let value := Objects.Value.primitive s.datum
    have literal := (ClassicForCount.pull value).1
    have ready := ForOf.Sparse.slot_read (i := 0) (cell := some value) literal
      (by decide) rfl
    have hit := AnnexIteration.read_iff.mpr ready
    rw [head,effect,sequence,SparseArray.literal_eq,
      show Objects.Arrays.literal (some 1) [some (.primitive s.datum)] =
        some (ClassicForCount.one value) from literal]
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [sequence,isolate_eq,trace_iff.mp hit]
    rfl

theorem head_iff : Trace (head e) s () t ↔ ClassicForLet.Evaluates s e t := by
  rw [Trace,trace_iff,head_eq,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]
  constructor
  · rintro rfl; exact ClassicForLet.exact_head _ _
  · intro ok; cases ok <;> rfl

def machine (e : Head) : Actions Scalar where
  init := (head e).bind fun _ => .done (.ok ())
  copy := .done (.ok ())
  test := .done (.ok (.primitive (.flag true)))
  body := .done (.stop none none)
  increment := .done (.ok ())

theorem model (e : Head) : Models (machine e) (ClassicForLet.active e) :=
  ⟨fun s => by dsimp only [machine];rw [sequence,head_eq];rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem breaks (e : Head) (s : Scalar) :
    Execution (machine e) [] 1 s (endOf (ClassicForLet.next s e)) :=
  (execution_iff (model e)).mpr (ClassicForLet.breaks s e).1

end JsProof.Test262.ClassicForLetComposition
