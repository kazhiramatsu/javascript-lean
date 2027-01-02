import FlowTypedArrayFactoryBuild
import FlowTypedCtorBufferStep
import Test262TypedRABBound

/-! Restrict index arithmetic to exact naturals. In particular the
division must be exact before the increment, and every intermediate
must have the indicated binary64 payload and ToIndex result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBound
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABBound (Form Exact Attempt backing live projected)
open TypedArrayStates (bufferId targetId)
open TypedCtorBufferComposition (invoke invoke_iff enter enter_iff)
variable {e : Element} {w n i : Nat} {f : Form} {q : Attempt} {p : TypedRABBound.Program}
open Objects.DataViews (toIndex)

def natural (n : Nat) : Code Unit Unit :=
  require ((Values.Number.ofNat n).finiteUnits = some (false,n*2^1074)) <|
    match toIndex (.ofNat n) with
    | .error _ => .blocked "invalid exact index"
    | .ok i => require (i = n) (.done ())

theorem natural_iff : Trace (natural n) () () () ↔ Exact n := by
  rw [Trace,Flow.VM.execution_iff,natural,require_iff,Exact]
  apply and_congr Iff.rfl
  cases toIndex (.ofNat n) with
  | error => exact ⟨fun h => (by cases h), fun h => nomatch h⟩
  | ok i => rw [require_iff,and_iff_left Runs.done,Except.ok.injEq]

def check (w : Nat) : Form → Code Unit Unit
  | .literal n => natural n
  | .minusWidth n =>
    (natural n).bind fun _ => (natural w).bind fun _ =>
      (natural (n-w)).bind fun _ => require (n-w+w = n) (.done ())
  | .quotientPlus n k =>
    (natural n).bind fun _ => (natural w).bind fun _ =>
      require (0 < w) <| (natural (n/w)).bind fun _ =>
        require (n/w*w = n) <| (natural k).bind fun _ => natural (n/w+k)

theorem test_iff {next : Code Unit Unit} {a : Prop} [Decidable a] :
    Trace (require a next) () () () ↔ a ∧ Trace next () () () := by
  rw [Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,require_iff]

theorem checked_iff : Trace (check w f) () () () ↔ f.Denotes w (f.value w) := by
  cases f with
  | literal n =>
    rw [check,natural_iff]
    exact ⟨.literal,fun run => by cases run; assumption⟩
  | minusWidth n =>
    rw [check,TypedArrayFactoryComposition.followed,TypedArrayFactoryComposition.followed,
      TypedArrayFactoryComposition.followed,natural_iff,natural_iff,natural_iff,test_iff,
      and_iff_left (Flow.VM.execution_iff.mpr Runs.done)]
    constructor
    · rintro ⟨a,b,c,d⟩; exact .subtract a b c d
    · intro proof; cases proof with
      | subtract a b c d => exact ⟨a,b,c,d⟩
  | quotientPlus n k =>
    rw [check,TypedArrayFactoryComposition.followed,TypedArrayFactoryComposition.followed,
      test_iff,TypedArrayFactoryComposition.followed,test_iff,TypedArrayFactoryComposition.followed,
      natural_iff,natural_iff,natural_iff,natural_iff,natural_iff]
    constructor
    · rintro ⟨a,b,c,d,e,f,g⟩; exact .divideAdd a b c d e f g rfl
    · intro proof; cases proof with
      | @divideAdd _ q _ _ a b c d e f g _ =>
        have hq : n/w = q := by rw [← e,Nat.mul_div_cancel _ c]
        rw [hq]
        exact ⟨a,b,c,d,e,f,by rw [← hq]; exact g⟩

end JsProof.Test262.ResizeBound
