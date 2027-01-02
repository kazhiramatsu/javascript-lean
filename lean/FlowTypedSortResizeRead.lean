import FlowTypedRABCell
import Test262TypedSortResizeCells

/-! Collect the live view from left to right. Run both indexed access
and physical byte reads, with the same list of returned values. -/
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

open Objects.Assign (indexKey)
open IteratorResizeEdit (memory Memory)
open ForOf.Resize (scalar)
variable {A : Type}

def collect (step : Nat → Code A V) : Nat → Nat → Code A (List V)
  | _,0 => .done []
  | i,n+1 => (step i).bind fun x =>
      (collect step (i+1) n).bind fun xs => .done (x::xs)

theorem split {step : Nat → Code A V} {start last : A} {rest : List V} :
    Trace (collect step i (n+1)) start (v::rest) last ↔
      ∃ mid, Trace (step i) start v mid ∧ Trace (collect step (i+1) n) mid rest last := by
  rw [Trace,Flow.VM.execution_iff,collect,Runs.bind_iff]
  constructor
  · rintro ⟨x,mid,first,more⟩
    obtain ⟨ys,_,tail,done⟩ := Runs.bind_iff.mp more
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
    cases eq
    exact ⟨_,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr tail⟩
  · rintro ⟨mid,first,tail⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp first,Runs.bind_iff.mpr
      ⟨_,_,Flow.VM.execution_iff.mp tail,.done⟩⟩

def logical (r : Region) (e : Element) (i : Nat) :=
  ResizeAccess.get r (format e).big owner (indexKey i)

theorem inert {h u : Memory} (ran : Trace (logical r e i) h v u) : u = h := by
  rw [logical,Trace,Flow.Linear.trace_iff,ResizeAccess.get_eq] at ran
  generalize IteratorResizeEdit.fetch r (format e).big h owner (indexKey i) = entry at ran
  cases entry <;> cases ran
  rfl

def Collected (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (i : Nat) (xs : List Nat) :=
  let values := xs.map fun x => Objects.Value.primitive (scalar e x)
  Trace (collect (ResizeAccess.read r e le) i xs.length) b values b ∧
  Trace (collect (logical r e) i xs.length) (memory s) values (memory s)

theorem collected_iff : Collected r s e le b i xs ↔ Reads r s e le b i xs := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .done,fun _ => ⟨.refl,.refl⟩⟩
  | cons x xs ih =>
    rw [Collected,List.length_cons,List.map_cons]
    dsimp only
    rw [split,split]
    constructor
    · rintro ⟨⟨u,a,b⟩,⟨h,c,d⟩⟩
      cases (ResizeAccess.read_iff.mp a).2
      cases inert c
      exact .step (ResizeAccess.read_at_iff.mp ⟨a,c⟩) (ih.mp ⟨b,d⟩)
    · intro run
      cases run with
      | step head next =>
        obtain ⟨a,c⟩ := ResizeAccess.read_at_iff.mpr head
        obtain ⟨b,d⟩ := ih.mpr next
        exact ⟨⟨_,a,b⟩,⟨_,c,d⟩⟩

end JsProof.Test262.TypedSortResizeComposition
