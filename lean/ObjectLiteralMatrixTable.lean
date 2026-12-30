import ObjectLiteralMatrixRows

/-! The table and closures occupy separate slots immediately following
the intrinsic projection. Neither enumeration nor the regexp collector
can overwrite a previous row or pair array. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)

def Keeps (h t : Heap Unit) :=
  ∀ {id o}, h.node id = some o → t.node id = some o

def Present (rs : List Row) (h : Heap Unit) :=
  h.node tableId = some (table (fields first rs)) ∧
  ∀ i, i < rs.length → h.node (first+i) = some LiteralCursor.function

variable {h t u : Heap Unit} {rs : List Row}

theorem Keeps.refl (h : Heap Unit) : Keeps h h := fun hit => hit

theorem Keeps.trans (left : Keeps h t) (right : Keeps t u) : Keeps h u :=
  fun hit => right (left hit)

theorem Present.kept (here : Present rs h) (kept : Keeps h t) : Present rs t :=
  ⟨kept here.1,fun i small => kept (here.2 i small)⟩

def base (n : Nat) : Heap Unit := ⟨List.replicate n LiteralCursor.function,()⟩

theorem replica {i n : Nat} (ok : i < n) :
    (base n).node i = some LiteralCursor.function := by
  induction n generalizing i with
  | zero => cases ok
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ ok)

theorem initial (rs : List Row) : Present rs (world (beginTable rs)) := by
  refine ⟨rfl,?_⟩
  intro i small
  rw [Nat.add_comm]
  exact replica small

def factory : Arrays.Factory Unit := ⟨some 3,fun _ state => state⟩
def getter : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem make {vs : List Value} (xs : List Object) (small : vs.length ≤ Arrays.maxLength) :
    ∃ i ys, create factory (world xs) vs = some (i,world ys) := by
  rw [create,Arrays.literal,List.length_map,ite_eq_left small]
  let o := Arrays.build factory.prototype vs.length (vs.map some)
  refine ⟨(world xs).nodes.length,xs ++ [o],?_⟩
  unfold world heap
  rw [← List.append_assoc]
  rfl

theorem make_rows (fs : Fields) (xs : List Object) :
    ∃ pairs ys events, Rows factory tableId (world xs) fs pairs (world ys) events := by
  induction fs generalizing xs with
  | nil => exact ⟨[],xs,[],.done⟩
  | cons field rest ih =>
    obtain ⟨key,value⟩ := field
    obtain ⟨id,ys,alloc⟩ := make (vs := item key value) xs
      (show 2 ≤ Arrays.maxLength by decide)
    obtain ⟨pairs,zs,events,more⟩ := ih ys
    exact ⟨.object id::pairs,zs,_,.next alloc more⟩

end JsProof.Objects.LiteralMatrix
