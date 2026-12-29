import ObjectBufferSlots
import ObjectRules

/-!
Ordinary [[Get]] preserves the actual receiver across the prototype link.
The projected heap retains the selected descriptor and a single possible branded object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers
open JsProof.Values

def Accessor.key (k : Accessor) := Key.string ((bytes k.name).map Char.toNat)
def accessor := Descriptor.accessor (some 1) none false true

/-- A projection onto the selected intrinsic and the receiver. Identities:
0 Object.prototype, 1 getter, 2 selected prototype, 3 opposite prototype,
4 the test receiver. No selected property resides on Object.prototype. -/
def realm (k : Accessor) (b : Option Slots) (inherits : Bool) : Heap (Option Slots) :=
  { nodes := [{}, {prototype := some 0},
       {prototype := some 0, properties := [(k.key,accessor)]},
       {prototype := some 0}, {prototype := some (if inherits then 2 else 3)}]
    extra := b }

def receiver (h : Heap (Option Slots)) : Value → Option Slots
  | .object 4 => h.extra
  | _ => none

def dispatch (k : Accessor) : Calls (Option Slots)
  | 1, x, _, h => (inspect k (receiver h x),h)
  | _, _, _, h => (.typeError,h)

def lookup (k : Accessor) (h : Heap (Option Slots)) (id : ObjectId) :=
  get (dispatch k) h id k.key (.object id) 2

theorem selected {k : Accessor} {h : Heap (Option Slots)} {id owner : ObjectId}
    (hit : search h id k.key 2 = some (some ⟨owner,accessor⟩)) :
    Search h id k.key 2 (some ⟨owner,accessor⟩) ∧
    lookup k h id = some (dispatch k 1 (.object id) [] h) ∧
    Get (dispatch k) h id k.key (.object id) 2 (inspect k (receiver h (.object id)),h) := by
  have ok : lookup k h id = some (dispatch k 1 (.object id) [] h) := by
    rw [lookup,get,hit]; rfl
  exact ⟨search_iff.mpr hit,ok,get_iff.mpr ok⟩

theorem inherited (k : Accessor) (b : Option Slots) :
    search (realm k b true) 4 k.key 2 = some (some ⟨2,accessor⟩) := by
  cases k <;> rfl

theorem read_inherited (k : Accessor) (b : Option Slots) :
    lookup k (realm k b true) 4 = some (inspect k b, realm k b true) :=
  (selected (k := k) (inherited k b)).2.1

theorem prototype (k : Accessor) (b : Option Slots) (inherits : Bool) :
    lookup k (realm k b inherits) 2 = some (.typeError,realm k b inherits) := by
  have hit : search (realm k b inherits) 2 k.key 2 = some (some ⟨2,accessor⟩) := by
    cases k <;> rfl
  exact (selected (k := k) hit).2.1

theorem no_slots (k : Accessor) :
    lookup k (realm k none true) 4 = some (.typeError,realm k none true) :=
  read_inherited k none

theorem inherited_return {k : Accessor} {b : Slots} {v : Value} {t : Heap (Option Slots)} :
    lookup k (realm k (some b) true) 4 = some (.normal v,t) ↔
    b.isShared = k.shared ∧ response k b = v ∧ t = realm k (some b) true := by
  rw [read_inherited]
  constructor
  · intro h
    obtain ⟨hit,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨s,se,same,eq⟩ := accepted.mp hit
    cases se
    exact ⟨same,eq,rfl⟩
  · rintro ⟨same,eq,rfl⟩
    rw [accepted.mpr ⟨b,rfl,same,eq⟩]

end JsProof.Objects.Buffers
