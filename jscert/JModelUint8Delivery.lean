import JModelUint8Suite
import FlowBufferMoveBytes

/-!
Factories have no retained destination on syntax failure. In-place
operations still write the decoded prefix. Relate that image to two
concrete sequences of stores at the actual byte offsets and preserve
other addresses under both endian choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8Delivery
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Objects.DataViews (Bytes zeros)
open BufferMoveComposition (fill fill_eq)

variable {b after : Target} {r : Decoded} {h t : Bytes} {id : Nat} {log : Uint8Suite.Log}

def Update (b : Target) (r : Decoded) (id : Nat) (h t : Bytes) :=
  Ends (fill id 0 b.bytes) zeros () h ∧
  Ends (fill id b.before.length r.bytes) h () t ∧
  (∀ le, Points id le h 0 b.bytes) ∧ (∀ le, Points id le t 0 (b.put r.bytes).bytes) ∧
  ∀ k j, k ≠ id ∨ j < b.before.length ∨ b.before.length+r.written ≤ j → t k j = h k j

theorem update_iff : Update b r id h t ↔ Copied b r id h t := by
  rw [Update,AsyncMachine.relation,Flow.Linear.store_iff,fill_eq,
    AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]
  exact ⟨fun ⟨a,c,d,e,f⟩ => ⟨a,c,d,e,f⟩,
    fun u => ⟨u.initial,u.store,u.previous,u.final,u.frame⟩⟩

theorem unchanged (u : Update b r id h t) (zero : r.written = 0) : h = t :=
  no_writes (update_iff.mp u) zero

def allocate (r : Decoded) : Code S Output :=
  if r.syntaxError then .done (.syntax none) else .done (.fresh r.bytes)

def store (b : Target) (r : Decoded) : Code S Output :=
  .read fun _ =>
    let changed := b.put r.bytes
    match r.answer with
    | none => .done (.syntax (some changed))
    | some report => .done (.stored changed report)

theorem allocate_eq (s : S) : effect (allocate r) s = some (create r,s) := by
  rw [allocate,create]
  cases r.syntaxError <;> rfl

theorem store_eq (s : S) : effect (store b r) s = some (commit b r,s) := by
  rw [store,effect,commit]
  cases r.answer <;> rfl

theorem abrupt (c : Committed b r (.syntax (some after))) :
    r.syntaxError = true ∧ after = b.put r.bytes ∧ ∀ id, ∃ h t, Update b r id h t := by
  obtain ⟨bad,same,mem⟩ := c.abrupt
  refine ⟨bad,same,fun i => ?_⟩
  obtain ⟨s,u,copy⟩ := mem i
  exact ⟨s,u,update_iff.mpr copy⟩

theorem normal {counts} (c : Committed b r (.stored after counts)) :
    after = b.put r.bytes ∧ counts = ⟨r.read,r.written⟩ ∧
    (∀ id, ∃ h t, Update b r id h t) ∧
    ∀ proto, (reportObject proto counts).creationOrder = [readKey,writtenKey] := by
  refine ⟨c.normal.2.1,c.normal.2.2.1,fun i => ?_,fun _ => (reported _ _).2.1⟩
  obtain ⟨s,u,copy⟩ := c.writes i
  exact ⟨s,u,update_iff.mpr copy⟩

end JsProof.JSCert.Registered.Uint8Delivery
