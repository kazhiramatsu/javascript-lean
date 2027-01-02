import FlowGlobalConstructorProbe

/-!
Recover the exact natural represented by the evaluated argument.
This is the inverse needed for Created, whose premises speak about
binary64 equality. The separate syntactic 4096-byte admission bound
is deliberately absent from the semantic rule for buffers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

open Objects.DataViews (toIndex index_natural)

def natural (value : Number) : Code Nat Nat :=
  match toIndex value with
  | .ok i => require (Number.ofNat i = value) (.done i)
  | .error _ => .blocked "index out of range"

theorem natural_iff {value i} :
    Trace (natural value) n i m ↔
      toIndex value = .ok i ∧ Number.ofNat i = value ∧ n = m := by
  unfold natural
  cases h : toIndex value with
  | error _ =>
    exact ⟨(fun bad => by rw [Trace,trace_iff] at bad;cases bad),(fun no => nomatch no.1)⟩
  | ok j =>
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff]
    constructor
    · rintro ⟨eq,rfl,rfl⟩;exact ⟨rfl,eq,rfl⟩
    · rintro ⟨same,eq,rfl⟩;cases same;exact ⟨eq,rfl,rfl⟩

def date (value : Number) : Code Nat Payload :=
  (natural value).bind fun ms => require (ms ≤ 8640000000000000) (.done (.date ms))

theorem date_iff {value payload} :
    Trace (date value) n payload m ↔
      Created .date [.datum (.number value)] payload ∧ n = m := by
  rw [date,bind_iff]
  constructor
  · rintro ⟨i,t,read,done⟩
    obtain ⟨_,rfl,rfl⟩ := natural_iff.mp read
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at done
    obtain ⟨bound,rfl,rfl⟩ := done
    exact ⟨.date bound,rfl⟩
  · rintro ⟨made,rfl⟩
    cases made with
    | date bound =>
      refine ⟨_,_,natural_iff.mpr ⟨index_natural (Nat.le_trans bound (by decide)),rfl,rfl⟩,?_⟩
      exact Flow.VM.execution_iff.mpr (require_iff.mpr ⟨bound,.done⟩)

def block (shared : Bool) (value : Number) : Code Nat Payload :=
  (natural value).bind fun length => .done (.block shared (GlobalConstructor.zeros length))

theorem all_zero {xs : List Nat} (valid : ∀ b ∈ xs, b = 0) :
    GlobalConstructor.zeros xs.length = xs := by
  unfold GlobalConstructor.zeros
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have same := ih (fun v mem => valid v (.tail _ mem))
    rw [List.length_cons,List.replicate_succ,same,valid x (.head _)]

theorem block_iff {shared value payload} :
    Trace (block shared value) n payload m ↔
      Created (.buffer shared) [.datum (.number value)] payload ∧ n = m := by
  rw [block,bind_iff]
  constructor
  · rintro ⟨i,t,read,done⟩
    obtain ⟨index,rfl,rfl⟩ := natural_iff.mp read
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    exact ⟨.block index (GlobalConstructor.zeroed _).1 (GlobalConstructor.zeroed _).2,rfl⟩
  · rintro ⟨made,rfl⟩
    cases made with
    | block index len valid =>
      refine ⟨_,_,natural_iff.mpr ⟨index,rfl,rfl⟩,done_iff.mpr ⟨?_,rfl⟩⟩
      rw [← len,all_zero valid]

end JsProof.Test262.GlobalConstructorComposition
