import JSiteDataKeep

/-! Check every property value in the complete initial object table.
The reflected predicate is exact on states satisfying StateOK. -/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def objectPayload (x : T) : Bool :=
  match x.atN 0 with
  | .obj o => propertiesOK o
  | _ => false

def rowPayload (p : T) := objectPayload (p.atN 1)

def checkTables (s : T) : Bool := (s.atN 0).args.all rowPayload

theorem read_payload {p : T} {o : Objects.Object} {c m : T}
    (eq : p.atN 1 = record o c m) : rowPayload p = propertiesOK o := by
  unfold rowPayload
  rw [eq]
  rfl

theorem StateOK.checkTables_iff {s : T} (hs : StateOK s) :
    checkTables s = true ↔ ES5Tables s := by
  obtain ⟨n,a⟩ := hs.allocation
  rw [checkTables,List.all_eq_true]
  have row {p : T} (mem : p ∈ (s.atN 0).args) :
      rowPayload p = true ↔ ES5Own s (first p) := by
    have bound : Bound (s.atN 0) (first p) := List.mem_map.mpr ⟨p,mem,rfl⟩
    obtain ⟨o,c,m,read,_,_⟩ := (hs.domain _).mpr bound
    change getObj s (first p) = record o c m at read
    have found : getObj s (first p) = p.atN 1 := getKey_member a.objects.1 mem _
    rw [read_payload (found.symm.trans read),hs.es5_iff read]
  constructor
  · intro all l live
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp live
    exact (row mem).mp (all _ mem)
  · intro ok p mem
    exact (row mem).mpr (ok _ (List.mem_map.mpr ⟨p,mem,rfl⟩))

theorem payload_slots (x v : T) : objectPayload (x.replaceAt 2 v) = objectPayload x := by
  have proj : (x.replaceAt 2 v).atN 0 = x.atN 0 := by
    change ((x.args.set 2 v)[0]?).getD _ = (x.args[0]?).getD _
    rw [List.getElem?_set_ne (by decide : (2 : Nat) ≠ 0)]
  unfold objectPayload
  rw [proj]

theorem payload_set {x : T} {k : String} {v : T} (h : objectPayload x = true) :
    objectPayload (setSlot x k v) = true := by
  unfold setSlot
  dsimp only
  split <;> simp only [payload_slots,h]

theorem payload_many {x : T} {ys : List (String × T)} (h : objectPayload x = true) :
    objectPayload (setSlots x ys) = true := by
  induction ys generalizing x with
  | nil => exact h
  | cons y ys ih => exact ih (payload_set h)

theorem payload_native {x l : T} {b : Bool} (h : objectPayload x = true) :
    objectPayload (nativeFn l b x) = true := payload_many h

theorem payload_modify {x : T} {b : Bool} (h : objectPayload x = true) :
    objectPayload (modify x fun o => {o with extensible := b}) = true := by
  unfold objectPayload at h
  cases x with
  | node tag xs =>
    cases xs with
    | nil => cases h
    | cons y ys => cases y <;> first | exact h | cases h
  | _ => cases h

theorem payload_next {k x : T} {xs : List T} (h : objectPayload x = true)
    (t : xs.all rowPayload = true) : (pair k x :: xs).all rowPayload = true :=
  (List.all_cons ..).trans ((Bool.and_eq_true ..).mpr ⟨h,t⟩)

theorem initial_payloads : checkTables initial = true := by
  change initialObjects.all rowPayload = true
  apply payload_next
  · apply payload_modify
    apply payload_many
    apply payload_native
    decide +kernel
  iterate 42
    apply payload_next
    · apply payload_native
      decide +kernel
  iterate 2
    apply payload_next
    · decide +kernel
    apply payload_next
    · apply payload_native
      decide +kernel
  iterate 2
    apply payload_next
    · apply payload_set
      decide +kernel
    apply payload_next
    · apply payload_native
      decide +kernel
  iterate 2
    apply payload_next
    · apply payload_native
      decide +kernel
  apply payload_next
  · decide +kernel
  apply payload_next
  · apply payload_native
    decide +kernel
  apply payload_next
  · apply payload_set
    decide +kernel
  apply payload_next
  · decide +kernel
  iterate 2
    apply payload_next
    · apply payload_native
      decide +kernel
  iterate 7
    apply payload_next
    · decide +kernel
  iterate 7
    apply payload_next
    · apply payload_native
      decide +kernel
  apply payload_next
  · decide +kernel
  exact rfl

theorem initial_tables : ES5Tables F.state_initial_0.val := by
  apply initial_typed_state.checkTables_iff.mp
  rw [state_projection]
  exact initial_payloads

end JsProof.JSCert.Typed.Invariant
