import FlowAnnexEvalBindings
import Test262AnnexBarrierLayer

/-!
ES2025 Annex B.3.2.1–2 and B.3.4. Walk the enclosing layers for
each syntactic name, before evaluating the block's choice. The simple
catch identifier contributes no exclusion. A pattern does. Only the
retained names can create aliases in the variable environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBarrierComposition
open Objects Flow.Linear AnnexBarrier
open AnnexEval (State Home V Form Block)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {path : List Layer} {x : AnnexEval.Name} {form : Form}
  {block : Block} {s t : State} {v : V} {strict : Bool}


open AnnexEval (Name)

def permits (x : Name) : List Layer → Code State Bool
  | [] => .done true
  | l::ls => .read fun _ =>
    if decide (l.conflict ≠ some x) then permits x ls else .done false

theorem permits_eq (x : Name) (path : List Layer) (s : State) :
    effect (permits x path) s = some (eligible path x,s) := by
  induction path with
  | nil => rfl
  | cons l ls ih =>
    rw [permits,effect,eligible,List.all_cons]
    cases decide (l.conflict ≠ some x) with
    | true => exact ih
    | false => rfl

theorem permits_iff : Trace (permits x path) s true t ↔ Eligible path x ∧ s = t := by
  rw [Trace,trace_iff,permits_eq,Option.some.injEq,Prod.mk.injEq,eligible_iff]

def collect (path : List Layer) : List Name → Code State (List Name)
  | [] => .done []
  | x::xs => (permits x path).bind fun yes =>
    (collect path xs).bind fun tail => .done (if yes then x::tail else tail)

theorem collect_eq (path : List Layer) (xs : List Name) (s : State) :
    effect (collect path xs) s = some (xs.filter (eligible path),s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,sequence,permits_eq,List.filter_cons]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,ih]
    rfl

def instantiate (home : Home) (path : List Layer) (form : Form) :=
  (collect path form.declarations).bind (AnnexEvalComposition.aliases .absent home false)

theorem instantiate_eq (home : Home) (path : List Layer) (form : Form) (s : State) :
    store (instantiate home path form) s = prepare home path form s := by
  rw [instantiate,store_continue (collect_eq ..),AnnexEvalComposition.aliases_eq]
  rfl

theorem instantiate_iff :
    Trace (instantiate home path form) s () t ↔
      AnnexEval.Aliases .absent home false (names path form) s t := by
  rw [Trace,store_trace,instantiate_eq,prepare_iff]

end JsProof.Test262.AnnexBarrierComposition
