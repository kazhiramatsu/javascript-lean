import FlowAnnexIterationPull
import FlowLinearIsolate

/-!
The lexical body runs between the first yielded value and the final
done response. For a fresh single-key object its body runs at the emission,
before any remaining prototype traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexIteration
open Objects Flow.Linear
open Values (Text)
open AnnexEvalComposition (Trace)
variable {S H : Type} {s t : S} {h : Heap H}


open ForOf.Sparse (Pull realm)
open AnnexEval (V)

def each (o : Object) (body : V → Code S Unit) : Code S Unit :=
  (isolate (realm o) (pull .direct o 0)).bind fun out =>
    match out.1 with
    | .value v =>
      (body v).bind fun _ =>
        (isolate out.2 (pull .direct o 1)).bind fun last =>
          match last.1 with
          | .done => .done ()
          | _ => .blocked "expected iterator exhaustion"
    | _ => .blocked "expected the first array value"

variable {o : Object} {v : V} {body : V → Code S Unit} {key : Text}

theorem each_eq (head : Pull .direct o 0 (.value v,realm o))
    (tail : Pull .direct o 1 (.done,realm o)) (body : V → Code S Unit) (s : S) :
    store (each o body) s = store (body v) s := by
  rw [each,store_bind,isolate_eq,pull_eq,head.computes]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [store_then]
  cases store (body v) s with
  | none => rfl
  | some t =>
    dsimp only [Bind.bind,Option.bind]
    rw [store_bind,isolate_eq,pull_eq,tail.computes];rfl

theorem each_iff (head : Pull .direct o 0 (.value v,realm o))
    (tail : Pull .direct o 1 (.done,realm o)) :
    Trace (each o body) s () t ↔ Trace (body v) s () t := by
  rw [Trace,Trace,store_trace,store_trace,each_eq head tail]

def enumerate (h : Heap H) (fuel : Nat) (body : V → Code S Unit) : Code S Unit :=
  (scan h (fun k => body (.primitive (.text k))) fuel (Objects.ForIn.start 0)).bind
    fun _ => .done ()

theorem enumerate_eq {fuel : Nat}
    (one : Objects.ForIn.run Objects.ForIn.still fuel h (Objects.ForIn.start 0) =
      some ([key],h)) (body : V → Code S Unit) (s : S) :
    store (enumerate h fuel body) s = store (body (.primitive (.text key))) s := by
  rw [enumerate,store_bind,scan_eq,one]
  dsimp only [Bind.bind,Option.bind]
  rw [visits,store_then]
  cases store (body (.primitive (.text key))) s <;> rfl

theorem enumerate_iff {fuel : Nat}
    (one : Objects.ForIn.run Objects.ForIn.still fuel h (Objects.ForIn.start 0) =
      some ([key],h)) :
    Trace (enumerate h fuel body) s () t ↔ Trace (body (.primitive (.text key))) s () t := by
  rw [Trace,Trace,store_trace,store_trace,enumerate_eq one]

end JsProof.Test262.AnnexIteration
