import FlowAnnexLocalArguments

/-!
Three implicit calls and one explicit parameter case share a function
heap. Each implicit call sees the heap left by its predecessor. The
assertion sequence is computed in source order, including both types.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


def argumentSequence (n : Nat) : Code State (List V) :=
  (calls .empty).bind fun x =>
    (calls .omitted).bind fun y =>
      (calls .rest).bind fun z =>
        .read fun w =>
          (explicitBody (num n)).bind fun (l,r) =>
            .read fun out =>
              .done (x ++ y ++ z ++ [str (w.functions.typeof l),str (out.functions.typeof r)])

def afterArguments (s : State) :=
  (AnnexLocal.named (transfer (transfer (transfer s))) "arguments").2

theorem sequence_eq (n : Nat) (s : State) :
    effect (argumentSequence n) s = some (AnnexLocal.expectedArguments,afterArguments s) := by
  rw [argumentSequence,next (calls_eq ..),next (calls_eq ..),next (calls_eq ..),effect,
    next (explicit_eq ..)]
  rfl

theorem sequence_iff {actual : List V} :
    Trace (argumentSequence n) {} actual t ↔
      AnnexLocal.argumentSequence n = some actual ∧ t = afterArguments {} := by
  rw [Trace,trace_iff,sequence_eq,AnnexLocal.fourteen]
  exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by cases a;cases b;rfl⟩

end JsProof.Test262.AnnexLocalComposition
