import FlowTypedSortResizeRead

/-! Sort writes target the same view in ascending index order.
The physical evidence is threaded alongside the single logical VM
trace. No command can change a cell through a stale view. -/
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
open ForOf.Resize (conversion)
open Objects.TypedArrays.NatSort (scalar)

def store (r : Region) (e : Element) : Nat → List Nat → Code Memory Unit
  | _,[] => .done ()
  | i,x::xs =>
    (ResizeAccess.put r (format e).big owner (indexKey i) (conversion e x)).bind fun
    | .normal () => store r e (i+1) xs
    | _ => .blocked "indexed write failed"

def Stored (r : Region) (e : Element) (le : Bool) :
    Nat → List Nat → Buffer → Block → Buffer → Block → Prop
  | _,[],s,b,t,d => s = t ∧ b = d
  | i,x::xs,s,b,t,d =>
    conversion e x = scalar (format e).big x ∧ ∃ u a,
      ResizeAccess.Written r s e le b i x u a ∧ Stored r e le (i+1) xs u a t d

theorem stored_iff : Stored r e le i xs s b t d ↔ Writes r e le i xs s b t d := by
  induction xs generalizing i s b with
  | nil =>
    rw [Stored]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro old; cases old; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [Stored]
    constructor
    · rintro ⟨same,_,_,one,rest⟩
      exact .step same (ResizeAccess.written_iff.mp one) (ih.mp rest)
    · intro old
      cases old with
      | step same one rest => exact ⟨same,_,_,ResizeAccess.written_iff.mpr one,ih.mpr rest⟩

theorem stored_trace (stored : Stored r e le i xs s b t d) :
    Trace (store r e i xs) (memory s) () (memory t) := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing i s b with
  | nil =>
    obtain ⟨rfl,_⟩ := stored
    exact .done
  | cons x xs ih =>
    obtain ⟨_,u,a,one,rest⟩ := stored
    exact Runs.bind_iff.mpr ⟨.normal (),memory u,Flow.VM.execution_iff.mp one.2.1,ih rest⟩

theorem unchanged_size (stored : Stored r e le i xs s b t d) : t.size = s.size := by
  induction xs generalizing i s b with
  | nil =>
    obtain ⟨rfl,_⟩ := stored
    rfl
  | cons x xs ih =>
    obtain ⟨_,_,_,one,rest⟩ := stored
    exact (ih rest).trans (ResizeAccess.written_iff.mp one).size

end JsProof.Test262.TypedSortResizeComposition
