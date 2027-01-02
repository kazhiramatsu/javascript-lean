import FlowTypedRABHelper
import Test262TypedSortResizeWriter

/-! Re-read the current witness for every loop condition, including
the test that exits the loop. Arithmetic precedes numeric adaptation
and the resulting write threads both representations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}

open Flow.Linear.Query (eval)
open Compound.ArithmeticNumber (sum product)
open ForOf.Resize (conversion)

def descending (twice : Bool) (i : Nat) : Code Unit Number :=
  let previous := if twice then product (.ofNat 2) (.ofNat i) else some (.ofNat i)
  fetch previous fun n => fetch (sum (.ofNat 10) n.negate) .done

theorem descending_eq (twice : Bool) (i : Nat) :
    eval (descending twice i) = expression twice i := by
  unfold descending expression
  rw [Flow.Linear.Query.lookup]
  by_cases doubled : twice = true
  · rw [ite_eq_left doubled,ite_eq_left doubled]
    exact Flow.Linear.continue_eq (fun _ => Flow.Linear.Query.read _)
  · rw [ite_eq_right doubled,ite_eq_right doubled]
    exact Flow.Linear.continue_eq (fun _ => Flow.Linear.Query.read _)

def width (r : Region) (e : Element) : Code Block Nat :=
  .read fun b => fetch (r.record e b).length .done

theorem width_iff :
    Trace (width r e) b n b ↔ (r.record e b).length = some n := by
  rw [Trace,Flow.Linear.trace_iff,width,effect,Flow.Linear.lookup]
  cases (r.record e b).length with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some m =>
    change some (m,b) = some (n,b) ↔ _
    rw [Option.some.injEq,Option.some.injEq,Prod.mk.injEq]
    exact and_iff_left rfl

inductive Initialized (twice : Bool) (e : Element) (le : Bool) :
    Nat → Buffer → Block → Buffer → Block → Prop where
  | exit {s : Buffer} {b : Block} {i : Nat} : Trace (width full e) b i b → Initialized twice e le i s b s b
  | body {s t z : Buffer} {b d last : Block} {i n : Nat} : Trace (width full e) b n b → i < n →
      Trace (descending twice i) () (.ofNat (seed twice i)) () →
      (∀ derived, Trace (ResizeAccess.convert e derived (seed twice i)) ()
        (conversion e (seed twice i)) ()) →
      ResizeAccess.Written full s e le b i (seed twice i) t d →
      Initialized twice e le (i+1) t d z last → Initialized twice e le i s b z last

theorem initialized_iff :
    Initialized twice e le i s b t d ↔ Seeded twice e le i s b t d := by
  constructor
  · intro ran
    induction ran with
    | exit viewed => exact .exit (width_iff.mp viewed)
    | body viewed bounded arithmetic cast wrote _ next =>
      rw [Trace,Flow.Linear.Query.trace,descending_eq] at arithmetic
      exact .body (width_iff.mp viewed) bounded arithmetic
        (fun derived => ResizeAccess.convert_iff.mp (cast derived)) (ResizeAccess.written_iff.mp wrote) next
  · intro ran
    induction ran with
    | exit viewed => exact .exit (width_iff.mpr viewed)
    | body viewed bounded arithmetic cast wrote _ next =>
      exact .body (width_iff.mpr viewed) bounded
        (by rw [Trace,Flow.Linear.Query.trace,descending_eq]; exact arithmetic)
        (fun derived => ResizeAccess.convert_iff.mpr (cast derived)) (ResizeAccess.written_iff.mpr wrote) next

end JsProof.Test262.TypedSortResizeComposition
