import Test262PropertyHelper
import ObjectDelete

/-! Immutable, non-enumerable ordinary data properties.
The helper probes preserve both
the descriptor and the original receiver. This applies to length on
String wrappers and prototype on the intrinsic constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringLocked
open Objects
open JsProof.Test262.Properties (Enumerates WriteProbe)
variable {S : Type} {h : Heap S} {i : ObjectId} {k : Key}
    {v other : Objects.Value}

def Locked (h : Heap S) (i : ObjectId) (k : Key) (v : Objects.Value) : Prop :=
  ∃ o, h.node i = some o ∧ o.own k = some (.data v false false false)

def value (h : Heap S) (i : ObjectId) (k : Key) : Option Objects.Value := do
  let o ← h.node i
  let .data v false false false ← o.own k | none
  return v

theorem value_iff : value h i k = some v ↔ Locked h i k v := by
  constructor
  · intro ok
    obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨d,own,last⟩ := Assign.bind_some_iff.mp rest
    cases d with
    | accessor => cases last
    | data _ w e c =>
      cases w <;> cases e <;> cases c <;> cases last
      exact ⟨o,hit,own⟩
  · rintro ⟨o,hit,own⟩
    exact Assign.bind_some_iff.mpr ⟨o,hit,Assign.bind_some_iff.mpr ⟨_,own,rfl⟩⟩

theorem Locked.read (ok : Locked h i k v) (call : Calls S) :
    Get call h i k (.object i) 1 (.normal v,h) := by
  obtain ⟨_,node,own⟩ := ok
  exact ⟨_,.own node own,.data⟩

theorem Locked.hidden (ok : Locked h i k v) : ¬Enumerates h i k := by
  obtain ⟨_,node,own⟩ := ok
  intro visited
  cases visited with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found missing =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at missing
    cases missing

def visits (k : Key) : List Key → Nat
  | [] => 0
  | x :: xs => if x = k then visits k xs + 1 else visits k xs

theorem Locked.count (ok : Locked h i k v) {xs : List Key}
    (allowed : ∀ q, q ∈ xs → Enumerates h i q) : visits k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have absent : x ≠ k := fun eq => ok.hidden (eq ▸ allowed x (.head _))
    rw [visits,ite_eq_right absent]
    exact ih (fun q mem => allowed q (.tail _ mem))

theorem Locked.delete (ok : Locked h i k v) :
    Deletion.Removed h i k (.normal false,h) ∧
      (Deletion.remove h i k).map (Deletion.enforce false) = some (.normal false,h) ∧
      (Deletion.remove h i k).map (Deletion.enforce true) = some (.typeError,h) := by
  obtain ⟨_,node,own⟩ := ok
  have rule : Deletion.Removed h i k (.normal false,h) := .locked node own rfl
  rw [Deletion.remove_iff.mpr rule]
  exact ⟨rule,rfl,rfl⟩

theorem Locked.write (ok : Locked h i k v) (call : Calls S) (trial : Objects.Value) :
    Set call h i k trial (.object i) 1 (.normal false,h) := by
  obtain ⟨_,node,own⟩ := ok
  exact ⟨_,.own node own,.readonly⟩

theorem Locked.probe (ok : Locked h i k v) (call : Calls S) (diff : v ≠ other) :
    WriteProbe call h i k v other false h :=
  ⟨h,v,ok.write call other,ok.read call,Bool.eq_false_iff.mpr
      (fun test => diff ((Properties.same_iff ..).mp test)),.inr ⟨rfl,rfl⟩⟩

def Proved (h : Heap S) (i : ObjectId) (k : Key) (v other : Objects.Value) :=
  Locked h i k v ∧ ¬Enumerates h i k ∧
    (∀ call : Calls S, WriteProbe call h i k v other false h) ∧
    Deletion.Removed h i k (.normal false,h) ∧ Locked h i k v

theorem Locked.verified (ok : Locked h i k v) (diff : v ≠ other) :
    Proved h i k v other :=
  ⟨ok,ok.hidden,(fun call => ok.probe call diff),ok.delete.1,ok⟩

end JsProof.Test262.StringLocked
