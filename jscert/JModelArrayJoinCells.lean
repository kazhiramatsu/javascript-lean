import Test262Reflexivity
import JModelArrayJoinGrowth

/-!
The saved count controls the loop. Each post-resize live cell is zero
and produces one ASCII digit. An absent suffix contributes empty pieces
but still participates in the ordinary Array join's separator positions.
No element conversion is another separator callback.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.BorrowedJoin
open Objects Test262
open Values (Text)
open TypedArrays (Witness)
open ArrayJoinGrowth (ops)
open TypedJoinGrowth (cell cells)
open TypedJoinDetach (changed)
open TypedArrayIndex (Snapshot)
open Flow.Linear (machine)
open DataViewFlow (Trace)
variable {w : Witness} {a : Snapshot} {s result : Text} {i n live : Nat} {big : Bool}

def units (live i : Nat) : Text := if i < live then [48] else []

def pieces (live : Nat) : Nat → Nat → List Text
  | _,0 => []
  | i,n+1 => units live i :: pieces live (i+1) n

theorem unit_length (live i n : Nat) : (pieces live i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ _ ih => rw [pieces,List.length_cons,ih]

theorem element_text :
    TypedJoin.digits (cell big live i) = some (units live i) := by
  rw [cell,units]
  by_cases j : i < live
  · rw [ite_eq_left j,ite_eq_left j]
    cases big
    · exact (by kernel_rfl : TypedJoin.digits (.number (.ofNat 0)) = some [48])
    · exact (by decide : TypedJoin.digits (.big 0) = some [48])
  · rw [ite_eq_right j,ite_eq_right j]
    rfl

theorem exists_cell {k : Nat} (inside : i < n) :
    ByteConversions.atIndex (cells big live k n) i = some (cell big live (k+i)) := by
  induction n generalizing k i with
  | zero => exact False.elim (Nat.not_lt_zero _ inside)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [cells,ByteConversions.atIndex,ih (Nat.lt_of_succ_lt_succ inside)]
      rw [Nat.add_assoc,Nat.add_comm 1]

structure Input (w : Witness) (a : Snapshot) (big : Bool) (live n : Nat) : Prop where
  object : w.id = a.record.id
  small : n ≤ Arrays.maxLength
  reads : TypedStorage.Indexed a.record a.little a.bytes (cells big live 0 n)

theorem Input.fetch (valid : Input w a big live n) (inside : i < n) (s : Text) :
    (ops w a s).base.get changed w.id (Assign.indexKey i) =
      some (.normal (.primitive (cell big live i)),changed) := by
  have atI := exists_cell (big := big) (k := 0) (live := live) inside
  rw [Nat.zero_add] at atI
  dsimp only [ops]
  rw [ite_eq_right (Arrays.indexKey_not_length (Nat.lt_of_lt_of_le inside valid.small))]
  rw [valid.object]
  exact (TypedStorage.indexed_iff.mp valid.reads) _ _ atI _ _ _ 1

theorem converted (w : Witness) (a : Snapshot) (s : Text) :
    ArrayJoin.element (ops w a s) changed (.primitive (cell big live i)) =
      some (.normal (units live i),changed) := by
  have piece := TypedJoin.element (h:=changed) (a:=a) (conv:=TypedJoinDetach.coercion s)
    (element_text (big:=big) (live:=live) (i:=i))
  generalize cell big live i = item at piece ⊢
  cases item <;> exact piece

theorem Input.position (valid : Input w a big live n) (inside : i < n) (s : Text) :
    Trace (atKey w a w.id (Assign.indexKey i)) changed (.normal (.primitive (cell big live i))) changed ∧
    Trace (Flow.JoinSchedule.element (methods w a s) (.primitive (cell big live i)))
      changed (.normal (units live i)) changed := by
  exact ⟨Flow.VM.execution_iff.mpr ((at_key (sep:=s) _ _).mpr (valid.fetch inside s)),
    Flow.VM.execution_iff.mpr ((Flow.JoinSchedule.element_iff (models w a s) _).mpr
      (converted w a s))⟩

theorem Input.normalize (valid : Input w a big live n) {xs : List Text} {t : Heap Nat}
    (picked : ArrayJoin.Picks (ops w a s) w.id changed i xs t)
    (bound : i + xs.length = n) : xs = pieces live i xs.length ∧ t = changed := by
  induction xs generalizing i with
  | nil =>
    cases picked
    exact ⟨rfl,rfl⟩
  | cons head rest ih =>
    rw [List.length_cons] at bound
    have less : i < n := by
      rw [← bound,Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    cases picked with
    | more field text tail =>
      cases Option.some.inj (field.symm.trans (valid.fetch less s))
      cases Option.some.inj (text.symm.trans (converted w a s))
      obtain ⟨suffix,frame⟩ := ih tail (by rw [Nat.succ_add,← Nat.add_succ]; exact bound)
      rw [List.length_cons,pieces]
      exact ⟨congrArg (List.cons _) suffix,frame⟩

theorem Input.answer (valid : Input w a big live n)
    (got : Captured w a s n) (run : Runs w a s (.normal result,changed) n) :
    result = ArrayJoin.render s 0 [] (pieces live 0 n) := by
  obtain ⟨_,xs,seen,count,out⟩ := saved got run
  have eq := (valid.normalize seen ((Nat.zero_add _).trans count)).1
  rw [count] at eq
  exact out.trans (congrArg (ArrayJoin.render s 0 []) eq)

end JsProof.JSCert.Registered.BorrowedJoin
