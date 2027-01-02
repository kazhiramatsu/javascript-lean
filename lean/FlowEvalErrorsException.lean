import FlowEvalErrorsScan

/-!
Throw the fresh object on the descriptor machine. A pending normal
continuation is skipped, even if it would itself modify the heap or
block. The same heap, prototype and return tag appear in the original
callback for every continuation, including those without a Flow model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalErrorsComposition
open Objects DescriptorScripts
open EvalErrors (Rule Facts)
open Descriptors (Code Computation expansion)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper : Bool}
  {p : EvalErrors.Program} {q : Rule} {qs : Facts}
  {proto : ObjectId} {result : Objects.Completion V} {src : String}


def error (proto : ObjectId) : Object := {prototype := some proto}

def raise (proto : ObjectId) : Computation :=
  .read fun h =>
    let (i,t) := h.allocate (error proto)
    .write t (.done (.throwValue (.object i)))

theorem raise_iff : Runs sys (raise proto) h result t ↔
    result = .throwValue (.object h.nodes.length) ∧ t = (h.allocate (error proto)).2 := by
  rw [raise,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact and_congr eq_comm eq_comm

def evaluate (p : EvalErrors.Program) (strict : Bool) (proto : ObjectId) : Computation :=
  (select p strict).bind fun _ => raise proto

theorem evaluate_iff : Runs sys (evaluate p strict proto) h result t ↔
    (∃ why, EvalErrors.Inner.reason p strict = some why) ∧
    result = .throwValue (.object h.nodes.length) ∧ t = (h.allocate (error proto)).2 := by
  rw [evaluate,Runs.bind_iff]
  constructor
  · rintro ⟨why,mid,read,act⟩
    obtain ⟨bad,rfl⟩ := select_iff.mp read
    exact ⟨⟨why,bad⟩,raise_iff.mp act⟩
  · rintro ⟨⟨why,bad⟩,out⟩
    exact ⟨why,h,select_iff.mpr ⟨bad,rfl⟩,raise_iff.mpr out⟩

def callback (p : EvalErrors.Program) (strict : Bool) (proto : ObjectId)
    (after : V → Computation) : Computation :=
  Flow.ObjectEffect.next (evaluate p strict proto) after

theorem interrupted {after : V → Computation} :
    Runs sys (callback p strict proto after) h result t ↔ Runs sys (evaluate p strict proto) h result t := by
  rw [callback,Flow.ObjectEffect.next,Runs.bind_iff]
  constructor
  · rintro ⟨tag,mid,ran,rest⟩
    obtain ⟨_,rfl,_⟩ := evaluate_iff.mp ran
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
    exact ran
  · intro ran
    obtain ⟨_,rfl,_⟩ := evaluate_iff.mp ran
    exact ⟨_,_,ran,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

abbrev Trace (op : Computation) (h : Store) (out : Objects.Completion V) (t : Store) :=
  Flow.VM.Trace expansion (Flow.VM.start op h) (Flow.VM.start (.done out) t)

theorem callback_iff (after : V → Computation)
    (k : V → Store → Option (Outcome State V)) :
    Trace (callback p strict proto after) h result t ↔
      EvalErrors.callback p strict h proto k = some (result,t) := by
  rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff,EvalErrors.callback]
  cases EvalErrors.Inner.reason p strict with
  | none =>
    exact ⟨fun ⟨⟨_,e⟩,_⟩ => (nomatch e),fun e => nomatch e⟩
  | some why =>
    constructor
    · rintro ⟨_,rfl,rfl⟩
      rfl
    · intro eq
      cases eq
      exact ⟨⟨why,rfl⟩,rfl,rfl⟩

theorem protected_prefix {after : V → Computation} (ran : Trace (callback p strict proto after) h result t) :
    result = .throwValue (.object h.nodes.length) ∧
    t.node h.nodes.length = some (error proto) ∧
    t.nodes.length = h.nodes.length + 1 ∧ t.extra = h.extra ∧
    ∀ i old, h.node i = some old → t.node i = some old := by
  rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff] at ran
  obtain ⟨_,tag,rfl⟩ := ran
  exact ⟨tag,Heap.node_allocate ..,by
    dsimp only [Heap.allocate]
    rw [List.length_append];rfl,rfl,fun _ _ old => Heap.allocate_preserves old _⟩

theorem unsupported (none : EvalErrors.Inner.reason p strict = .none) (after : V → Computation) :
    ¬ Trace (callback p strict proto after) h result t := by
  rw [Trace,Flow.VM.execution_iff,interrupted,evaluate_iff,none]
  exact fun ⟨⟨_,e⟩,_⟩ => nomatch e

end JsProof.Test262.EvalErrorsComposition
