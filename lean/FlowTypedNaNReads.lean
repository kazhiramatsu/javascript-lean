import FlowLinearGuard
import FlowDataViewEvents
import Test262TypedNaNCopyBytes

/-! Ascending comparison on two views of one byte store. Neither
view is allowed to alter the store. Endianness is not fixed even
when the two views are byte-sized. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open GeneratorMeta (V)
open TypedArrayIndex (Snapshot)
open TypedNaNCopy (Equal)
open Flow.Linear (require require_iff)
open Flow (Runs)
abbrev Projection := Bytes → Nat → V

def cell (w : Witness) (le : Bool) : Projection :=
  fun s => (Snapshot.mk w le s).value

def inspect (l r : Projection) : Nat → Code Bytes Unit
  | 0 => .done ()
  | n+1 => (inspect l r n).bind fun _ =>
    .read fun s => .read fun t => require (l s n = r t n) (.done ())

variable {l r : Projection}

theorem inspect_iff :
    Trace (inspect l r n) s () t ↔ s = t ∧ ∀ i, i < n → l s i = r s i := by
  rw [Trace,Flow.VM.execution_iff]
  induction n generalizing t with
  | zero =>
    exact ⟨fun ok => ⟨(Runs.done_iff.mp ok).2,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      fun ⟨eq,_⟩ => Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  | succ n ih =>
    rw [inspect,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,u,first,last⟩
      obtain ⟨rfl,earlier⟩ := ih.mp first
      obtain ⟨eq,out⟩ := require_iff.mp (Runs.read_iff.mp (Runs.read_iff.mp last))
      refine ⟨(Runs.done_iff.mp out).2,fun i live => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ live) with h|rfl
      · exact earlier _ h
      · exact eq
    · rintro ⟨rfl,all⟩
      exact ⟨(),s,ih.mpr ⟨rfl,fun i h => all i (Nat.lt_succ_of_lt h)⟩,
        .read (.read (require_iff.mpr ⟨all n (Nat.lt_succ_self _),.done⟩))⟩

def Compared (a b : Witness) (n : Nat) (s : Bytes) :=
  a.length = some n ∧ b.length = some n ∧
    ∀ le, Trace (inspect (cell a le) (cell b le) n) s () s

theorem compared_iff : Compared a b n s ↔ Equal a b n s :=
  ⟨fun ⟨u,v,read⟩ => ⟨u,v,fun le => (inspect_iff.mp (read le)).2⟩,
    fun ok => ⟨ok.first,ok.second,fun le => inspect_iff.mpr ⟨rfl,ok.values le⟩⟩⟩

def nanCells (a : Witness) (le : Bool) :=
  inspect (cell a le) (fun _ _ => .primitive nan) count

theorem nanCells_iff : Trace (nanCells a le) s () s ↔
    ∀ i, i < count → (Snapshot.mk a le s).value i = .primitive nan :=
  ⟨fun ok => (inspect_iff.mp ok).2,fun h => inspect_iff.mpr ⟨rfl,h⟩⟩

end JsProof.Test262.NaNFlow
