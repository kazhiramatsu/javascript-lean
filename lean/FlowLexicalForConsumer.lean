import FlowLexicalForProbe
import Test262LexicalForConsumer

/-!
Use an independent counter to check each pair of closure calls. The
consumer takes the producer state as input. It never computes that state
from a formula. A failed first call skips its partner, the next copy
and the increment.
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
open ClassicForComposition (execution_iff)
open LexicalFor (finished failure)
variable {w : JumpLet.Frame}


def second (p : LexicalFor.Program) (actual : LexicalFor.State) (i : Nat) : Code JumpLet.Frame Bool :=
  match p.second,actual.b with
  | none,none => .done true
  | some (_,e),some s => verify true s e i
  | _,_ => .blocked "wrong lane count"

def compare (p : LexicalFor.Program) (actual : LexicalFor.State) (i : Nat) : Code JumpLet.Frame Bool :=
  (verify false actual.a p.first i).bind fun ok =>
    if ok then second p actual i else .done false

def producedState (p : LexicalFor.Program) := final p.phase p.n p.other

theorem fits (ok : valid p = true) (offset : Nat) :
    (series p.phase p.n offset).saved.length ≤ Objects.Arrays.maxLength := by
  rw [valid,Bool.and_eq_true,decide_eq_true_iff] at ok
  rw [LexicalFor.length]
  exact ok.1

theorem second_eq (ok : valid p = true) (i : Nat) (w : JumpLet.Frame) :
    effect (second p (producedState p) i) w =
      some ((match p.second with
        | some (offset,e) => LexicalFor.verify (p.secondary offset) e i
        | none => true),w) := by
  unfold second producedState final LexicalFor.Program.other
  dsimp only
  cases p.second with
  | none => rfl
  | some pair =>
    obtain ⟨offset,e⟩ := pair
    exact verify_eq (fits ok offset) true e i w

theorem compare_eq (ok : valid p = true) (i : Nat) (w : JumpLet.Frame) :
    effect (compare p (producedState p) i) w = some (LexicalFor.pass p i,w) := by
  rw [compare,sequence,LexicalFor.pass]
  change (effect (verify false p.primary p.first i) w >>= _) = _
  have fit : p.primary.saved.length ≤ Objects.Arrays.maxLength := fits ok 0
  rw [verify_eq fit]
  cases LexicalFor.verify p.primary p.first i
  · rfl
  · exact second_eq ok i w

def consumer (p : LexicalFor.Program) (actual : LexicalFor.State) :
    ClassicForComposition.Actions JumpLet.Frame where
  init := .done (.ok ())
  copy := .read fun s => .write s.copy (.done (.ok ()))
  test := .read fun s => .done (.ok (flag (decide (s.index < p.n))))
  body := .read fun s => (compare p actual s.index).bind fun ok =>
    .done (if ok then .normal (some .undef) else .raised (.test none))
  increment := .read fun s => .write (s.bump 0) (.done (.ok ()))

theorem consumer_models (ok : valid p = true) :
    Models (consumer p (producedState p)) (LexicalFor.consumer p) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro w
  dsimp only [consumer]
  rw [effect,sequence,compare_eq ok]; rfl

def Checked (p : LexicalFor.Program) (i : Nat) :=
  Probe false p.primary p.first i ∧
  ∀ offset e, p.second = some (offset,e) → Probe true (p.secondary offset) e i

theorem checked_iff : Checked p k ↔ LexicalFor.Checked p k :=
  and_congr probe_iff (forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr Iff.rfl probe_iff)

theorem checked_at (ok : valid p = true) :
    Trace (compare p (producedState p) k) w true w ↔ Checked p k := by
  rw [Trace,trace_iff,compare_eq ok,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,
    LexicalFor.pass_iff ok,checked_iff]

end JsProof.Test262.LexicalForComposition
