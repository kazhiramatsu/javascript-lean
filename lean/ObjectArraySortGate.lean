import ObjectArraySort

/-!
Comparator validation in §23.1.3.30 and §23.1.3.34. Given a non-callable
non-undefined comparator, the very first failure is independent of the
receiver, length hooks, method, fuel and all possible subsequent effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Gate
open Values

variable {S : Type} {ops : Ops S} {h : Heap S} {v : Value}

def Rejected (ops : Ops S) (h : Heap S) (v : Value) :=
  v ≠ .undef ∧ ops.comparison h v = some none

theorem before_receiver (bad : Rejected ops h v) (m : Method) (r : Value) :
    prepare ops h ⟨m,r,v⟩ = some (.typeError,h) ∧
    Executes ops h ⟨m,r,v⟩ (.typeError,h) 0 ∧
    ∀ fuel, invoke ops h ⟨m,r,v⟩ fuel = some (.typeError,h) := by
  have first := not_callable (r:=⟨m,r,v⟩) bad.2
  exact ⟨first,.typeError first,fun _ => invoke_iff.mpr ⟨0,.typeError first,Nat.zero_le _⟩⟩

theorem independent {m r out n} (bad : Rejected ops h v)
    (ran : Executes ops h ⟨m,r,v⟩ out n) : out = (.typeError,h) ∧ n = 0 := by
  have first := (before_receiver bad m r).1
  cases ran with
  | typeError e => rw [first] at e; cases e; exact ⟨rfl,rfl⟩
  | thrown e | readError e | readThrown e | ordered e => rw [first] at e; cases e

theorem same_failure {S' : Type} {other : Ops S'} {t : Heap S'}
    (bad : Rejected ops h v) (also : other.comparison t v = ops.comparison h v)
    (m k : Method) (r s : Value) :
    Executes ops h ⟨m,r,v⟩ (.typeError,h) 0 ∧
    Executes other t ⟨k,s,v⟩ (.typeError,t) 0 :=
  ⟨(before_receiver bad m r).2.1,
    (before_receiver (ops:=other) (h:=t) (v:=v) ⟨bad.1,also.trans bad.2⟩ k s).2.1⟩

end JsProof.Objects.ArraySort.Gate
