import FlowEvalObject
import Test262EvalResultControl

/-!
Global variables in the two-slot language read ordinary data and
require an existing binding before assignment. The same assignment
plan runs against either the caller or private storage. It preserves
attributes, object identities and other keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


def globals : Projection Objects.Object State :=
  projection State.global (fun s g => {s with global := g})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def read (x : Slot) := globals.lift id (EvalObject.value x.key)

theorem read_eq (x : Slot) (s : State) :
    effect (read x) s = (s.read x).map fun v => (v,s) := by
  rw [read,lift_eq,EvalObject.value,effect,State.read]
  dsimp only [globals,projection]
  cases s.global.own x.key with
  | none => rfl
  | some d => cases d <;> rfl

theorem read_iff : Trace (read x) s v t ↔ s.read x = some v ∧ t = s := by
  rw [Trace,trace_iff,read_eq]
  cases s.read x with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some a => exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by cases a;cases b;rfl⟩

def declare (x : Slot) (del : Bool) := globals.lift id (AnnexEvalComposition.declare x.key del)

theorem declare_eq (x : Slot) (del : Bool) (s : State) :
    store (declare x del) s = s.declare x del := by
  rw [declare,AnnexEvalComposition.lift_store,AnnexEvalComposition.declare_eq,State.declare]
  dsimp only [globals,projection]
  cases LexicalDynamic.declare s.global x.key del <;> rfl

def assign (x : Slot) (v : V) :=
  (read x).bind fun _ => globals.lift id (EvalObject.put x.key v)

theorem assign_eq (x : Slot) (v : V) (s : State) :
    store (assign x v) s = s.assign x v := by
  rw [assign,store_bind,read_eq,State.assign]
  cases s.read x with
  | none => rfl
  | some a =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [AnnexEvalComposition.lift_store,EvalObject.put_eq]
    dsimp only [globals,projection]
    cases LexicalDynamic.put s.global x.key v <;> rfl

theorem assign_iff : Trace (assign x v) s () t ↔ s.assign x v = some t := by
  rw [Trace,store_trace,assign_eq]

theorem preserves {e d : Bool}
    (had : s.global.own x.key = some (.data v true e d)) (w : V) :
    ∃ t, Trace (assign x w) s () t ∧ t.global.own x.key = some (.data w true e d) ∧
      t.objects = s.objects ∧ ∀ q, q ≠ x.key → t.global.own q = s.global.own q := by
  obtain ⟨_,step,rest⟩ := EvalResult.assign_exact had w
  exact ⟨_,assign_iff.mpr step,rest⟩

def initializeVar (n : Nat) (del : Bool) :=
  (declare .varX del).bind fun _ => assign .varX (num n)

theorem init_eq (n : Nat) (del : Bool) (s : State) :
    store (initializeVar n del) s =
      (s.declare .varX del >>= fun u => u.assign .varX (num n)) := by
  rw [initializeVar,store_then,declare_eq]
  exact continue_eq fun u => assign_eq ..

end JsProof.Test262.EvalResultComposition
