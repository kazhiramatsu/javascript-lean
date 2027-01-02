import FlowLexicalForProduce
import FlowLexicalMemory
import FlowAnnexIterationPull
import Test262LexicalForProbe

/-!
The consumer reads the actual array slot and checks the identity of
the function at that index before invoking it. The two snapshot calls
are observations in separate stores. Missing results cannot satisfy
the predicate. Array capacity is required only for agreement with the
source model's list lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ClassicForComposition (Execution Models Actions)
open LexicalFor (Local Phase Ref capture push origin flag final pushed)
variable {phase : LexicalFor.Phase} {n k offset : Nat}
open LexicalFor (Expect array pick series reference accepts valid)
open ForOf.Sparse (calls realm receiver)
variable {p : LexicalFor.Program} {s : Local} {e : Expect} {right : Bool}


def get (i : Nat) :=
  AnnexIteration.read calls 0 (Objects.Assign.indexKey i) receiver 3

def sample (mem : ForOf.Lexical.Memory) (f : Ref) (v : Objects.Value) : Code JumpLet.Frame Bool :=
  (snapshot mem (LexicalMemory.invoke f.fn)).bind fun seen =>
    .done (accepts v (seen.map Prod.fst))

theorem sample_eq (mem : ForOf.Lexical.Memory) (f : Ref) (v : Objects.Value) (w : JumpLet.Frame) :
    effect (sample mem f v) w = some (accepts v (f.fn.invoke mem),w) := by
  rw [sample,sequence,snapshot_eq,LexicalMemory.invoke_eq]
  cases f.fn.invoke mem <;> rfl

def atIndex (right : Bool) (s : Local) (i : Nat) (f : Ref) (v : Objects.Value) :
    Code JumpLet.Frame Bool :=
  (snapshot (realm (array right s.saved)) (get i)).bind fun seen =>
    match seen with
    | some (.normal (.object id),_) =>
      if id = LexicalFor.identity right f then sample s.current.cell.memory f v
      else .done false
    | _ => .done false

theorem atIndex_eq {f : Ref} (fits : s.saved.length ≤ Objects.Arrays.maxLength)
    (hit : pick s.saved k = some f) (right : Bool) (v : Objects.Value) (w : JumpLet.Frame) :
    effect (atIndex right s k f v) w =
      some (accepts v (f.fn.invoke s.current.cell.memory),w) := by
  have read : effect (get k) (realm (array right s.saved)) =
      some (.normal (reference right f),realm (array right s.saved)) :=
    trace_iff.mp (AnnexIteration.read_iff.mpr (LexicalFor.indexed fits hit right))
  rw [atIndex,sequence,snapshot_eq,read]
  dsimp only [Bind.bind,Option.bind,reference]
  rw [ite_eq_left rfl,sample_eq]

def verify (right : Bool) (s : Local) (e : Expect) (k : Nat) : Code JumpLet.Frame Bool :=
  if e.value k ≤ 2^53 then
    match pick s.saved k with
    | some f => atIndex right s k f (ForOf.Lexical.num (e.value k))
    | none => .done false
  else .done false

theorem verify_eq (fits : s.saved.length ≤ Objects.Arrays.maxLength) (right : Bool)
    (e : Expect) (i : Nat) (w : JumpLet.Frame) :
    effect (verify right s e i) w = some (LexicalFor.verify s e i,w) := by
  rw [verify,LexicalFor.verify]
  by_cases ok : e.value i ≤ 2^53
  · rw [ite_eq_left ok,decide_eq_true ok,Bool.true_and]
    cases hit : pick s.saved i with
    | none => rfl
    | some f => exact atIndex_eq fits hit right _ _
  · rw [ite_eq_right ok,decide_eq_false ok,Bool.false_and]; rfl

def Probe (right : Bool) (s : Local) (e : Expect) (i : Nat) :=
  e.value i ≤ 2^53 ∧ ∃ ref,
    pick s.saved i = some ref ∧
    Trace (get i) (realm (array right s.saved)) (.normal (reference right ref))
      (realm (array right s.saved)) ∧
    Trace (LexicalMemory.invoke ref.fn) s.current.cell.memory
      (.normal (ForOf.Lexical.num (e.value i))) s.current.cell.memory

theorem probe_iff : Probe right s e k ↔ LexicalFor.Probe right s e k :=
  and_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (and_congr AnnexIteration.read_iff
      (LexicalMemory.invoke_iff.trans (and_iff_left rfl))))

theorem verify_iff {w : JumpLet.Frame} (fits : s.saved.length ≤ Objects.Arrays.maxLength) :
    Trace (verify right s e k) w true w ↔ Probe right s e k := by
  rw [Trace,trace_iff,verify_eq fits,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,
    LexicalFor.verify_iff right fits,probe_iff]

end JsProof.Test262.LexicalForComposition
