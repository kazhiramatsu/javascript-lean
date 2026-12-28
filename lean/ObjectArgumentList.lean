import ObjectArgumentStop

/-!
CreateListFromArrayLike, including the initial LengthOfArrayLike.
Get and conversion can each mutate the heap or throw. The two equivalences
below characterize all supported returns and all supported exceptions.
In particular the original receiver is used again after every getter.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type} {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}
variable {A B : Type}

def chain (first : Option (Outcome S A))
    (next : A → Heap S → Option (Outcome S B)) : Option (Outcome S B) :=
  first.bind (fun a => Outcome.bind a next)

variable {first : Option (Outcome S A)} {next : A → Heap S → Option (Outcome S B)}

theorem chain_ok {v : B} :
    chain first next = some (.normal v,t) ↔
      ∃ x s, first = some (.normal x,s) ∧ next x s = some (.normal v,t) := by
  constructor
  · intro eq
    obtain ⟨⟨tag,u⟩,hit,more⟩ := Assign.bind_some_iff.mp eq
    cases tag with
    | normal x => exact ⟨x,u,hit,more⟩
    | _ => cases more
  · rintro ⟨x,u,hit,more⟩
    rw [chain,hit]
    exact more

theorem chain_bad :
    chain first next = some (failure error,t) ↔
      first = some (failure error,t) ∨
      ∃ x s, first = some (.normal x,s) ∧ next x s = some (failure error,t) := by
  constructor
  · intro eq
    obtain ⟨⟨tag,u⟩,hit,more⟩ := Assign.bind_some_iff.mp eq
    cases tag with
    | normal x => exact .inr ⟨x,u,hit,more⟩
    | typeError | throwValue =>
      left
      cases error <;> cases more
      exact hit
  · rintro (early | ⟨x,u,hit,more⟩)
    · rw [chain,early]
      cases error <;> rfl
    rw [chain,hit]
    exact more

def size (ops : Ops S) (h : Heap S) (i : ObjectId) : Option (Outcome S Offset) :=
  chain (ops.get h i lengthKey) (fun x u => ops.convert u x)

def provide (ops : Ops S) (budget : Nat) : ListFrom S := fun h i =>
  chain (size ops h i) fun len s => walk ops i s 0 (toLength len) budget

def Measured (ops : Ops S) (h : Heap S) (i : ObjectId) (n : Nat) (s : Heap S) : Prop :=
  ∃ x u len, ops.get h i lengthKey = some (.normal x,u) ∧
    ops.convert u x = some (.normal len,s) ∧ toLength len = n

def Collected (ops : Ops S) (h : Heap S) (i budget : Nat)
    (xs : List Value) (t : Heap S) : Prop :=
  ∃ n s, Measured ops h i n s ∧ n ≤ budget ∧ PrefixReads ops i s 0 n xs t

theorem collected_iff : provide ops budget h i = some (.normal xs,t) ↔
    Collected ops h i budget xs t := by
  unfold provide size
  rw [chain_ok]
  constructor
  · rintro ⟨len,s,first,steps⟩
    obtain ⟨x,u,hit,converted⟩ := chain_ok.mp first
    exact ⟨toLength len,s,⟨x,u,len,hit,converted,rfl⟩,normal_iff.mp steps⟩
  · rintro ⟨n,s,⟨x,u,len,hit,converted,rfl⟩,done⟩
    exact ⟨len,s,chain_ok.mpr ⟨x,u,hit,converted⟩,normal_iff.mpr done⟩

theorem Collected.measured (ok : Collected ops h i budget xs t) :
    xs.length ≤ budget ∧ ∃ s, Measured ops h i xs.length s := by
  obtain ⟨n,s,read,room,seen⟩ := ok
  rw [seen.length]
  exact ⟨room,s,read⟩

def Failed (ops : Ops S) (h : Heap S) (i budget : Nat)
    (error : Option Value) (t : Heap S) : Prop :=
  ops.get h i lengthKey = some (failure error,t) ∨
  (∃ x u, ops.get h i lengthKey = some (.normal x,u) ∧
    ops.convert u x = some (failure error,t)) ∨
  ∃ n s, Measured ops h i n s ∧ Stopped ops i s 0 n budget error t

theorem failed_iff : provide ops budget h i = some (failure error,t) ↔
    Failed ops h i budget error t := by
  unfold provide size
  rw [chain_bad,chain_bad,or_assoc]
  constructor
  · rintro (bad | bad | ⟨len,s,first,bad⟩)
    · exact .inl bad
    · exact .inr (.inl bad)
    obtain ⟨x,u,hit,converted⟩ := chain_ok.mp first
    exact .inr (.inr ⟨toLength len,s,⟨x,u,len,hit,converted,rfl⟩,stopped bad⟩)
  · rintro (bad | bad | ⟨n,s,⟨x,u,len,hit,converted,rfl⟩,bad⟩)
    · exact .inl bad
    · exact .inr (.inl bad)
    exact .inr (.inr ⟨len,s,chain_ok.mpr ⟨x,u,hit,converted⟩,stopped_iff.mpr bad⟩)

end JsProof.Objects.FunctionDispatch.Effects
