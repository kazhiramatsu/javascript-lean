import FlowEvalCellsLookup
import FlowAnnexIterationPull

/-!
An unresolved name causes a fresh ReferenceError. Constructor validation
runs on that error's heap and follows its prototype. The lookup must leave
the post-allocation heap unchanged. The caller receives this heap explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}


open EvalCells (sameHeap ctor Missing)

def validate (x : String) (i : Nat) (h : Heap) : Code Store Heap :=
  (isolate h (AnnexIteration.read (context x).calls i (key "constructor")
    (.object i) h.nodes.length)).bind fun
      | (.normal c,k) => require (c = .object ctor) (insist (sameHeap k h) (.done h))
      | _ => .blocked "constructor read failed"

theorem validate_eq (x : String) (i : Nat) (h : Heap) (s : Store) :
    effect (validate x i h) s = (do
      let (.normal c,k) ← Objects.get (context x).calls h i (key "constructor")
        (.object i) h.nodes.length | none
      guard (c = .object ctor)
      guard (sameHeap k h)
      pure h : Option Heap).map fun result => (result,s) := by
  rw [validate,sequence,isolate_eq,AnnexIteration.read_eq]
  cases Objects.get (context x).calls h i (key "constructor") (.object i) h.nodes.length with
  | none => rfl
  | some p =>
    obtain ⟨out,k⟩ := p
    cases out with
    | normal c =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [require_eq]
      cases (guard (c = .object ctor) : Option Unit) <;> cases sameHeap k h <;> rfl
    | _ => rfl

def missing (chain : Scope) (x : String) : Code Store Heap :=
  (absent chain x).bind fun unresolved => insist unresolved <|
    .read fun s => (isolate s.heap (Flow.ObjectEffect.lift fun h =>
      Env.read (context x) h none)).bind fun
        | (.throwValue (.object i),h) => validate x i h
        | _ => .blocked "missing ReferenceError"

theorem missing_eq (chain : Scope) (x : String) (s : Store) :
    effect (missing chain x) s = (EvalCells.missing s chain x).map fun h => (h,s) := by
  rw [missing,sequence,absent_eq,EvalCells.missing]
  cases EvalCells.absent s chain x with
  | false => rfl
  | true =>
    dsimp only [Bind.bind,Option.bind,insist]
    rw [ite_eq_left rfl,effect,sequence,isolate_eq,implementation_eq (Flow.ObjectEffect.atomic _)]
    exact validate_eq x s.heap.nodes.length (EvalCells.reference s.heap).2 s

theorem missing_iff : Trace (missing chain x) s h t ↔ Missing s chain x h ∧ s = t := by
  rw [Trace,trace_iff,missing_eq,←EvalCells.missing_iff]
  cases EvalCells.missing s chain x with
  | none => exact ⟨(fun bad => nomatch bad), fun ⟨bad,_⟩ => nomatch bad⟩
  | some u =>
    constructor
    · intro hit;cases hit;exact ⟨rfl,rfl⟩
    · rintro ⟨hit,rfl⟩;cases hit;rfl

end JsProof.Test262.EvalCellsComposition
