import FlowClassicForInput
import FlowClassicForFinish
import Test262ClassicForCheck

/-!
A break carries the preceding assignment's value. The counter branch
keeps its original operand even when the increment reaches the 2^53
rounding boundary. A true counter guard therefore has no finite exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicFor (Input Store point prototypes proto remember)
open Objects.Properties (truthy)
variable {x : Input} {v : Objects.Value} {h : Store}
open ClassicFor (Final Block before assertion)
variable {p : ClassicFor.Program} {n : Nat} {b : Block}
  {s : ClassicFor.Frame} {r : Final ClassicFor.Frame}


def body : Block → Code ClassicFor.Frame ForOf.Exit
  | .breakOnEntry => .read fun s =>
    .write {s with flag := true} (.done ((ForOf.Exit.stop none none).fill (some (.bool true))))
  | .counter _ => .read fun s =>
    .write {s with count := ClassicFor.successor s.count} (.done (.normal (some (.num s.count))))

def branch (b : Block) : Actions ClassicFor.Frame where
  init := .read fun s => .write {s with i := some 0} (.done (.ok ()))
  copy := .done (.ok ())
  test := .read fun s => .done (.ok s.operand)
  body := body b
  increment := .done (.ok ())

theorem branch_models (b : Block) : Models (branch b) (ClassicFor.machine b) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro s
  cases b <;> rfl

theorem no_counter (expected : Nat) (yes : truthy v = true) :
    ¬ Execution (branch (.counter expected)) [] n (before v h) r :=
  fun run => ClassicFor.no_limit expected yes ((execution_iff (branch_models _)).mp run)

def validate (b : Block) (out : Answer) : Code ClassicFor.Frame Answer :=
  .read fun s => insist (assertion b s) (.done out)

theorem validate_iff {out value : Answer} {t : ClassicFor.Frame} :
    Trace (validate b out) s value t ↔ ClassicFor.Returns b s ∧ out = value ∧ s = t := by
  rw [Trace,trace_iff,validate,effect,← ClassicFor.returns_iff]
  cases assertion b s with
  | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | true =>
    rw [and_iff_right rfl]
    exact trace_iff.symm.trans done_iff

def client (b : Block) (n : Nat) : Code ClassicFor.Frame Answer :=
  (finishAt (branch b) [] n).bind (validate b)

theorem client_iff :
    Trace (client b n) s (r.phase,r.exit) r.state ↔
      Execution (branch b) [] n s r ∧ ClassicFor.Returns b r.state := by
  rw [client,continue_iff]
  constructor
  · rintro ⟨⟨phase,exit,u⟩,front,last⟩
    obtain ⟨ok,eq,state⟩ := validate_iff.mp last
    obtain ⟨p,e⟩ := Prod.mk.inj eq
    dsimp only at p e state
    subst phase exit u
    exact ⟨front,ok⟩
  · rintro ⟨front,ok⟩
    exact ⟨r,front,validate_iff.mpr ⟨ok,rfl,rfl⟩⟩

end JsProof.Test262.ClassicForComposition
