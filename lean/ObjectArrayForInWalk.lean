import ObjectArrayForInDense
import ObjectForInTotal

/-! The shared ordinary for-in cursor visits each initialized index.
The heap is unchanged. Enumeration makes no call through an accessor
and the hidden length property contributes no iteration. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.DenseForIn
open Values
open Assign (indexKey lengthKey)

def heap (o : Object) : Heap Unit := ⟨[o],()⟩

def keys (o : Object) (names : List Text) :=
  ForIn.Walk ForIn.still (heap o) (ForIn.start 0) names (heap o)

def allRead (P : Value → Prop) (o : Object) (names : List Text) :=
  ∀ k ∈ names, ∃ v, Search (heap o) 0 (.string k) 1 (some ⟨0,.fresh v⟩) ∧ P v

def covers (n : Nat) (names : List Text) :=
  ∀ i, i < n → (Nat.toDigits 10 i).map Char.toNat ∈ names

variable {P : Value → Prop} {o : Object} {n : Nat} {names : List Text}

theorem Dense.walk (ok : Dense P o n) : ∃ ks, keys o ks := by
  have node : (heap o).node 0 = some o := rfl
  have done : ForIn.From (heap o) o.prototype 1 := by
    rw [ok.top]
    exact fun _ _ bound => ForIn.stop rfl bound
  obtain ⟨ks,run⟩ := ForIn.from_node node done [] _ (Nat.le_refl _)
  exact ⟨ks,ForIn.sound run⟩

theorem Dense.covers (ok : Dense P o n) (ran : keys o names) :
    DenseForIn.covers n names := by
  intro i small
  obtain ⟨v,own⟩ := ok.filled i small
  apply ((ForIn.Walk.exact _ ran).2.2 _).mpr
  exact ⟨0,1,0,.fresh v,rfl,.own (o := o) rfl own,rfl⟩

theorem Dense.allRead (ok : Dense P o n) (ran : keys o names) :
    DenseForIn.allRead P o names := by
  intro k mem
  have seen := ((ForIn.Walk.exact _ ran).2.2 k).mp mem
  have node : (heap o).node 0 = some o := rfl
  cases own : o.own (.string k) with
  | none =>
    have passed := (ForIn.parent_visible node own).mp seen
    obtain ⟨_,_,_,_,parent,_⟩ := passed
    rw [ok.top] at parent
    cases parent
  | some d =>
    obtain ⟨_,v,_,_,rfl,good⟩ := ok.safe _ _ own ((ForIn.own_visible node own).mp seen)
    exact ⟨v,.own node own,good⟩

def exactNames (n : Nat) (names : List Text) :=
  ∀ k, k ∈ names ↔ ∃ i, i < n ∧ Key.string k = indexKey i

theorem Dense.exactNames (ok : Dense P o n) (ran : keys o names) :
    DenseForIn.exactNames n names := by
  intro k
  constructor
  · intro mem
    obtain ⟨v,sought,_⟩ := ok.allRead ran k mem
    cases sought with
    | own node atKey =>
      change some o = _ at node
      cases node
      obtain ⟨i,_,small,eq,_⟩ := ok.safe _ _ atKey rfl
      exact ⟨i,small,eq⟩
    | parent _ _ _ impossible => cases impossible
  · rintro ⟨i,small,key⟩
    have same := Key.string.inj key
    rw [same]
    exact ok.covers ran _ small

def Executed (P : Value → Prop) (xs : List Value) :=
  Constructs none [] (some empty) ∧
  ∃ o names, Writes 0 empty xs o ∧ lengthOf o = some (xs.length,true) ∧
    keys o names ∧ names.Nodup ∧ exactNames xs.length names ∧ allRead P o names

theorem enumerated {xs : List Value} (small : xs.length ≤ maxLength)
    (each : ∀ v ∈ xs, P v) : Executed P xs := by
  obtain ⟨obj,w,full⟩ := writes (fresh P) (xs := xs) (by rw [Nat.zero_add]; exact small) each
  rw [Nat.zero_add] at full
  obtain ⟨ks,run⟩ := full.walk
  exact ⟨construct_iff.mp (construct_empty _),obj,ks,w,full.size,run,
    (ForIn.Walk.exact _ run).2.1,full.exactNames run,full.allRead run⟩

end JsProof.Objects.Arrays.DenseForIn
