import FlowEvalGlobalBegin
import Test262BlockRedeclare

/-!
Collect the declarations for a single name. A function takes
precedence over all var declarations. Its prototype and function are
allocated consecutively before definition and ordinary assignment
of the nondeletable global property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockRedeclareComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open GeneratorMeta (V key)
open BlockRedeclare (ScriptState fnValue data post own expected leaked expectedResult clause)
open Completions (Scalar)
open Completions.Flow (Clause)
variable {s t u : ScriptState} {strict fallback : Bool} {x : String}
  {p : BlockRedeclare.Program} {v : Scalar}

abbrev origin := BlockRedeclare.start
abbrev DeclKind := BlockRedeclare.Kind

def scan : List DeclKind → Code ScriptState (Option DeclKind)
  | [] => .done none
  | .functionDecl :: _ => .done (some .functionDecl)
  | .variableDecl :: tail => (scan tail).bind fun result => .done (result.or (some .variableDecl))

theorem scan_eq (xs s) : effect (scan xs) s = some (BlockRedeclare.collapse xs,s) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    cases d with
    | functionDecl => rfl
    | variableDecl => rw [scan,sequence,ih];rfl

theorem function_first {xs} :
    Trace (scan xs) s (some .functionDecl) t ↔ BlockRedeclare.Kind.functionDecl ∈ xs ∧ s = t := by
  rw [Trace,trace_iff,scan_eq,Option.some.injEq,Prod.mk.injEq,BlockRedeclare.function_first]

def add (o : Objects.Object) : Code ScriptState Objects.ObjectId :=
  .read fun s =>
    let (i,h) := s.functions.heap.allocate o
    .write {s with functions := {s.functions with heap := h}} (.done i)

def allocate (x : String) : Code ScriptState Objects.ObjectId :=
  .read fun s => (add (FunctionNew.ordinaryPrototype (s.functions.heap.nodes.length+1))).bind fun proto =>
    (add (FunctionNew.ordinaryFunction x 0 proto)).bind fun addr => .read fun t =>
      .write {t with functions := t.functions.mark addr .ordinary} (.done addr)

theorem allocate_eq (x s) : effect (allocate x) s =
    some ((FunctionNew.ordinary s.functions.heap x 0).1,BlockRedeclare.allocate s x) := by
  rfl

theorem origin_pair (x) : Trace (allocate x) origin BlockRedeclare.idFn
    (BlockRedeclare.allocate origin x) := by
  rw [Trace,trace_iff,allocate_eq]
  exact congrArg (fun i => some (i,BlockRedeclare.allocate origin x))
    (FunctionNew.pair origin.functions.heap x 0).1

def create (x : String) : Code ScriptState Unit :=
  (allocate x).bind fun addr =>
    (EvalGlobalComposition.define x (.full (data (.object addr)))).bind fun _ =>
      EvalGlobalComposition.write x (.object addr)

theorem create_eq (x) : store (create x) origin = BlockRedeclare.createFn x := by
  rw [create,store_continue (trace_iff.mp (origin_pair x)),store_then,
    EvalGlobalComposition.define_eq,BlockRedeclare.createFn]
  dsimp only [origin,fnValue]
  cases Objects.Properties.define (BlockRedeclare.allocate BlockRedeclare.start x).globals (key x)
      (.full (data (.object BlockRedeclare.idFn))) with
  | none => rfl
  | some g => exact EvalGlobalComposition.write_eq ..

theorem create_iff :
    Trace (create x) origin () t ↔ BlockRedeclare.Defined x t := by
  rw [Trace,store_trace,create_eq,BlockRedeclare.created_iff]

theorem pair (ran : Trace (create x) origin () t) :
    origin.functions.heap.node BlockRedeclare.idFn = none ∧
    origin.functions.heap.node BlockRedeclare.proto = none ∧ BlockRedeclare.Pair x t :=
  ⟨(BlockRedeclare.fresh_pair x).1,(BlockRedeclare.fresh_pair x).2.1,(create_iff.mp ran).pair⟩

end JsProof.Test262.BlockRedeclareComposition
