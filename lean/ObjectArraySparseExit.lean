import ObjectArrayRange
import ObjectArrayEdit

/-!
A finite prefix that throws is sufficient for a full execution. The
suffix exists as a list in the proof only. A normal prefix, even if
large, never certifies the unvisited suffix.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.ArraySparseExit

private theorem early {k n : Nat} (small : k ≤ n) :
    ∃ rest, List.range n = List.range k ++ rest := by
  induction small with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | @step n _ ih =>
    obtain ⟨tail,eq⟩ := ih
    exact ⟨tail ++ [n],by rw [List.range_succ,eq,List.append_assoc]⟩

def descending : Nat → Nat → List Nat
  | _,0 => []
  | n,k+1 => (n-1) :: descending (n-1) k

private theorem late {k n : Nat} (small : k ≤ n) :
    ∃ rest, (List.range n).reverse = descending n k ++ rest := by
  induction k generalizing n with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    cases n with
    | zero => cases small
    | succ n =>
      obtain ⟨tail,eq⟩ := ih (Nat.le_of_succ_le_succ small)
      refine ⟨tail,?_⟩
      rw [List.range_succ,List.reverse_append,eq]
      rfl

variable {S : Type} {h t u : Heap S} {i n k : Nat} {e v : Value}

def lower (i n k : Nat) :=
  (List.range k).map fun j => ArrayRange.Action.exchange i j (n-1-j)

def upper (i n k : Nat) :=
  (descending n k).map fun j => ArrayEdit.Action.move i j (1+j)

def copies (p : ArrayEdit.Plan) (k : Nat) :=
  (List.range k).map fun j => ArrayEdit.Action.copy p.source p.target (p.start+j) j

theorem reverse {ops : ArrayRange.Ops S} {r : ArrayRange.Request}
    (ready : ArrayRange.prepare ops h r = some (.normal (.reverse i n),t))
    (enough : k ≤ n/2)
    (failed : ArrayRange.perform ops t (lower i n k) = some (.throwValue e,u)) :
    ∃ work, ArrayRange.Executes ops h r (.throwValue e,u) work := by
  have steps : ArrayRange.Steps ops t (ArrayRange.Plan.reverse i n).script (.throwValue e,u) := by
    obtain ⟨rest,eq⟩ := early enough
    rw [ArrayRange.Plan.script,eq,List.map_append]
    exact (ArrayRange.perform_iff.mp failed).stops_after (by intro no;cases no)
  exact ⟨_,.ready ready steps⟩

private theorem stopped {ops : ArrayEdit.Ops S} {jobs : List ArrayEdit.Action}
    {tr : ArrayEdit.Trace S} (steps : ArrayEdit.Steps ops h jobs tr)
    (abrupt : tr.result ≠ .normal ()) (tail : List ArrayEdit.Action) :
    ArrayEdit.Steps ops h (jobs ++ tail) tr := by
  induction steps with
  | done => exact False.elim (abrupt rfl)
  | typeError first => exact .typeError first
  | thrown first => exact .thrown first
  | more first _ ih => exact .more first (ih abrupt)

variable {ops : ArrayEdit.Ops S} {r : ArrayUpdate.Request} {seen : List ArrayEdit.Action}

theorem unshift
    (ready : ArrayUpdate.prepare ops h r = some (.normal (.ends (ArrayEnds.insert i n 0 [v])),t))
    (enough : k ≤ n)
    (failed : ArrayEdit.perform ops t (upper i n k) = some ⟨.throwValue e,u,seen⟩) :
    ∃ work, ArrayUpdate.Executes ops h r (.throwValue e,u) work := by
  have steps : ArrayEdit.Steps ops t (ArrayUpdate.Plan.ends (ArrayEnds.insert i n 0 [v])).script
      ⟨.throwValue e,u,seen⟩ := by
    obtain ⟨rest,eq⟩ := late enough
    rw [ArrayUpdate.Plan.script,ArrayEnds.unshift_nonempty,eq,List.map_append,
      List.append_assoc,List.append_assoc]
    exact stopped (ArrayEdit.perform_iff.mp failed) (by intro no;cases no) _
  exact ⟨_,.ready ready steps⟩

theorem cut {p : ArrayEdit.Plan}
    (ready : ArrayUpdate.prepare ops h r = some (.normal (.cut p),t))
    (enough : k ≤ p.count)
    (failed : ArrayEdit.perform ops t (copies p k) = some ⟨.throwValue e,u,seen⟩) :
    ∃ work, ArrayUpdate.Executes ops h r (.throwValue e,u) work := by
  have steps : ArrayEdit.Steps ops t (ArrayUpdate.Plan.cut p).script
      ⟨.throwValue e,u,seen⟩ := by
    obtain ⟨rest,eq⟩ := early enough
    rw [ArrayUpdate.Plan.script,ArrayEdit.Plan.script,ArrayEdit.Plan.copies,eq,
      List.map_append,List.append_assoc]
    exact stopped (ArrayEdit.perform_iff.mp failed) (by intro no;cases no) _
  exact ⟨_,.ready ready steps⟩


end JsProof.Objects.ArraySparseExit
