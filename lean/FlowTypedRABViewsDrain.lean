import FlowTypedRABViewsMatch
import Test262TypedRABViewsStage

/-! For each successful helper query execute one pull per expected row
and one final pull. Compare the Number projection of the output, including
the index component of an entry pair. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeViews
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (machine Code isolate require)
open Flow (Runs)
variable {k : IteratorResize.Kind} {r : Region} {p : IteratorResize.Plan}
  {e : Element} {le : Bool} {s u : IteratorResize.State} {b c : Block}
  {w : Level} {out : Answer} {x y : Row} {z : Final}

open IteratorRegrow (rows)
open ResizeIteration (logical logical_iff)

theorem count (xs : List Nat) (k : IteratorResize.Kind) (i : Nat) :
    (rows k i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases k <;> exact congrArg Nat.succ (ih (i+1))

def drain (s : Buffer) (r : Region) (k : IteratorResize.Kind) (xs : List Nat) : Code Unit Unit :=
  (isolate {memory:=s} (logical ⟨r,k,none⟩ (xs.length + 1))).bind fun
    | (.typeError,_) => .blocked "required a done result"
    | (.complete,t) =>
      require (t.rev.map observe = (rows k 0 xs).reverse.map observe) (.done ())

theorem drained {mem : Buffer} {xs : List Nat} (image : Image e le mem b)
    (act : IteratorResize.Trace e le ⟨r,k,none⟩ {memory:=mem} b (iterator k).active z c)
    (done : z.1 = .complete) (seen : z.2.rev.reverse = rows k 0 xs) :
    DataViewFlow.Trace (drain mem r k xs) () () () := by
  obtain ⟨n,t,eq,ran,obs⟩ := projects (u:={memory:=mem}) rfl image act done rfl rfl
  have size := congrArg List.length seen
  rw [List.length_reverse,count] at size
  change z.2.index = 0 + n at eq
  rw [Nat.zero_add] at eq
  have len : n = xs.length := eq.symm.trans size
  cases len
  have rev := congrArg List.reverse seen
  rw [List.reverse_reverse] at rev
  rw [rev] at obs
  rw [DataViewFlow.Trace,Flow.VM.execution_iff,drain,Runs.bind_iff]
  exact ⟨(.complete,t),(),Flow.Linear.isolate_iff.mpr
    ⟨Flow.VM.execution_iff.mp (logical_iff.mpr ran),rfl⟩,
    Flow.Linear.require_iff.mpr ⟨obs.symm,.done⟩⟩

end JsProof.Test262.ResizeViews
