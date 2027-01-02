import FlowForOfTypedRead
import FlowForOfTypedClient

/-!
Project each concrete run onto the old byte relation. In the other
direction a successful prefix of the live list engine constructs a VM
execution through concrete bytes and preserves every table entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}
open ByteConversions (Field)
open ForOfComposition (execute execute_eq)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Fixed)
open TypedArrayConversion (element signature)
open ForOf.Typed (Writes Initialization Mirrors converted)
variable {a : Fixed} {le : Bool} {i x : Nat} {f : Field} {h k : Bytes} {xs : List Nat}
open ForOf.Typed (Action applyEdit queue ByteRun)
variable {n : Nat} {w v : Scalar}

def rounds (a : Fixed) (f : Field) (le : Bool) (e : Option Edit) :
    Nat → World → Code Bytes World
  | 0,s => .done s
  | n+1,s => (sample a f le s).bind fun (value,y,ys) =>
    (edit a f le e).bind fun _ =>
      rounds a f le e n (s.advance e (.num value) y ys)

theorem projection (tr : Trace (rounds a f le e n s) h t k) :
    ByteRun a f le e n s h t k := by
  induction n generalizing s h with
  | zero =>
    obtain ⟨rfl,rfl⟩ := done_iff.mp tr
    exact .done
  | succ n ih =>
    obtain ⟨⟨x,y,ys⟩,u,saw,rest⟩ := bind_iff.mp tr
    obtain ⟨inside,got,_,expected,same,shift,rfl⟩ := sample_iff.mp saw
    obtain ⟨_,action,tail⟩ := then_iff.mp rest
    exact .more inside got expected (by rw [expected];rfl) same shift
      (edited action) (ih tail)

theorem simulate (pre : ForOf.Prefix (ForOf.Typed.engine e) [] n v s w t)
    (short : s.expected.length ≤ 4) (ok : allowed f a.count e = true)
    (before : Mirrors a f le s.table h) :
    ∃ k, Trace (rounds a f le e n s) h t k ∧ Mirrors a f le t.table k := by
  induction pre generalizing h with
  | zero => exact ⟨h,done_iff.mpr ⟨rfl,rfl⟩,before⟩
  | @more s value u out after n v w t load ran again _ ih =>
    obtain ⟨x,atIndex,scalar,eq⟩ := ForOf.Typed.fetched load
    subst u
    subst value
    obtain ⟨y,ys,expected,same,post⟩ := ForOf.Typed.successful ran again
    subst after
    rw [expected,List.length] at short
    have size : ys.length < 4 := short
    have ready := ForOf.Typed.projected y ys size
    have inside := ForOf.Typed.cell_length atIndex
    rw [before.size] at inside
    have saw : Trace (sample a f le s) h (x,y,ys) h :=
      sample_iff.mpr ⟨inside,before.read _ _ atIndex,atIndex,expected,same,
        by rw [expected];exact ready.2,rfl⟩
    obtain ⟨next,wrote,updated⟩ := modify ok before
    obtain ⟨k,more,final⟩ := ih (Nat.le_of_lt size) updated
    exact ⟨k,bind_iff.mpr ⟨(x,y,ys),h,saw,then_iff.mpr ⟨next,wrote,more⟩⟩,final⟩

theorem outside {id : Objects.ObjectId} (other : id ≠ a.buffer)
    (tr : Trace (rounds a f le e n s) h t k) (pos : Nat) : k id pos = h id pos := by
  induction n generalizing s h with
  | zero => cases (done_iff.mp tr).2; rfl
  | succ n ih =>
    obtain ⟨⟨x,y,ys⟩,u,saw,rest⟩ := bind_iff.mp tr
    obtain ⟨_,_,_,_,_,_,rfl⟩ := sample_iff.mp saw
    obtain ⟨mid,wrote,tail⟩ := then_iff.mp rest
    have first : mid id pos = h id pos := by
      cases e with
      | none => cases (done_iff.mp wrote).2; rfl
      | some w => exact (written wrote).outside (.inl other)
    exact (ih tail).trans first

end JsProof.Test262.ForOfTypedComposition
