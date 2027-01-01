import FlowBufferBuildOptions

/-!
Validate the requested length against the chosen maximum before
reading the prototype. Allocate the identity and mark the allocation
attempt before consulting the supplied host policy. Rejection returns
that allocated heap, while an unknown policy answer blocks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBuildComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferBuild
open DataViewFlow (Trace)
variable {r : Request} {h t : State} {host : Host} {v : Objects.Value} {err : Build.Error}
  {fresh : Fresh} {c : Case} {p xs ys : BufferBuild.Program}
  {strict : Bool} {receipt : Step Fresh} {results : List (Step Fresh)}


def reserve (host : Host) (shared : Bool) (n : Nat) (m : Option Nat) (proto : ObjectId) :
    Action Fresh :=
  .read fun h =>
    let (id,t) := h.allocate {prototype := some proto}
    .write t <| .read fun reserved =>
      .write (mark reserved (.allocate (requested shared n m) m)) <|
        fetch (host shared n m) fun ok =>
          if ok then
            fetch (Slots.create shared n m) fun slots => .done (.ok ⟨id,proto,slots⟩)
          else .done (.error .range)

theorem reserve_eq (host : Host) (shared : Bool) (n : Nat) (m : Option Nat) (proto : ObjectId)
    (h : State) :
    effect (reserve host shared n m proto) h = allocate host shared n m proto h := by
  rw [reserve,effect,effect,effect,effect,allocate]
  cases host shared n m with
  | none => rfl
  | some ok =>
    cases ok with
    | false => rfl
    | true => cases Slots.create shared n m <;> rfl

def chooseParent (host : Host) (r : Request) (n : Nat) (m : Option Nat) : Action Fresh :=
  if n ≤ m.getD n then chain (parent r) (reserve host r.shared n m)
  else .done (.error .range)

theorem choose_eq (host : Host) (r : Request) (n : Nat) (m : Option Nat) (h : State) :
    effect (chooseParent host r n m) h = Build.choose host r n m h := by
  rw [chooseParent,Build.choose]
  split
  · exact chain_eq (parent_eq r h) (reserve_eq host r.shared n m)
  · rfl

def construct (host : Host) (r : Request) : Action Fresh :=
  if r.target = .absent then .done (.error .type)
  else chain (quantity r (r.length.value 0)) fun n =>
    chain (maximum r) (chooseParent host r n)

theorem create_eq (host : Host) (r : Request) :
    effect (construct host r) (setup r) = create host r := by
  rw [construct,create]
  dsimp only
  split
  · rfl
  · apply chain_eq (quantity_eq ..)
    intro n h
    exact chain_eq (maximum_eq r h) (choose_eq host r n)

theorem created {result : Except Build.Error Fresh} :
    Trace (construct host r) (setup r) result t ↔ Created host r (result,t) := by
  rw [Trace,trace_iff,create_eq,create_iff]

theorem success (done : Trace (construct host r) (setup r) (.ok fresh) t) :
    ∃ n h m mid proto u, Trace (quantity r (r.length.value 0)) (setup r) (.ok n) h ∧
    Trace (maximum r) h (.ok m) mid ∧ n ≤ m.getD n ∧ Trace (parent r) mid (.ok proto) u ∧
    host r.shared n m = some true ∧ Slots.create r.shared n m = some fresh.slots ∧
    fresh.id = u.nodes.length ∧ fresh.parent = proto ∧
    t.extra = u.extra ++ [.allocate (requested r.shared n m) m] := by
  obtain ⟨n,h,m,mid,proto,u,length,size,capacity,selected,rest⟩ := (created.mp done).success
  exact ⟨n,h,m,mid,proto,u,converted.mpr length,checked.mpr size,capacity,
    parent_iff.mpr selected,rest⟩

theorem early {n m : Nat} (bad : m < n) :
    Trace (chooseParent host r n (some m)) h (.error .range) h := by
  rw [Trace,trace_iff,choose_eq]
  exact before_prototype _ _ _ _ _ bad

theorem failedGetter {n : Nat} {m : Option Nat} (fit : n ≤ m.getD n)
    (bad : Trace (parent r) h (.error err) t) :
    Trace (chooseParent host r n m) h (.error err) t := by
  rw [Trace,trace_iff,choose_eq]
  exact before_allocation _ _ _ _ _ fit (parent_iff.mp bad)

end JsProof.Test262.BufferBuildComposition
