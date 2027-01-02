import FlowTypedTransferRaw
import FlowTypedCtorNewData
import Test262TypedSetCopyRaw

/-! Consecutive reads are from a fixed view and heap at a specified
point in the source. The byte-copy witness records both dispatch and
the separate physical move with the same initial and final bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCopyComposition
open TypedSetCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V}
  {xs : Column} {le : Bool}

def read (a : Witness) (le : Bool) (h : Bytes) : Nat → Column → Code Unit Unit
  | _,[] => .done ()
  | i,x::more =>
      (expect ((Snapshot.mk a le h).value i = .primitive x)).bind fun _ =>
        read a le h (i+1) more

theorem read_iff : Trace (read a le h i xs) () () () ↔
    ∀ k v, atIndex xs k = some v → (Snapshot.mk a le h).value (i+k) = .primitive v := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro _ k v eq; cases k <;> cases eq
    · exact fun _ => .refl
  | cons x xs ih =>
    rw [read,followed,expect_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ k v eq
      cases k with
      | zero => cases eq; exact first
      | succ k =>
        have r := rest k v eq
        rw [Nat.add_assoc,Nat.add_comm 1 k] at r
        exact r
    · intro all
      refine ⟨all 0 x rfl,?_⟩
      intro k v m
      rw [Nat.add_assoc,Nat.add_comm 1 k]
      exact all (k+1) v m

theorem contents_iff : Trace (read a le h 0 xs) () () () ↔ Contents a le h xs := by
  rw [read_iff]
  constructor
  · intro all i x m
    have val := all i x m
    rw [Nat.zero_add] at val; exact val
  · intro all i x m; rw [Nat.zero_add]; exact all i x m

def Bits (a b : Witness) (x : V) (i n m : Nat) (h t : Bytes) :=
  Flow.TypedTransfer.Execution (Flow.TypedTransfer.rawPort (slots a b) (load a b))
    (remote a b x) (rawOps (slots a b) (load a b))
    ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩ ∧
  Flow.TypedTransfer.Cloned a b i n m h t

theorem bits_iff : Bits a b v i n m h t ↔ EqualKind a b v i n m h t := by
  rw [Bits,Flow.TypedTransfer.execution_iff (Flow.TypedTransfer.raw_models _ _),
    Flow.TypedTransfer.cloned_iff]
  exact ⟨fun ⟨ran,copied⟩ => ⟨ran,copied⟩,fun ok => ⟨ok.run,ok.exact⟩⟩

end JsProof.Test262.TypedSetCopyComposition
