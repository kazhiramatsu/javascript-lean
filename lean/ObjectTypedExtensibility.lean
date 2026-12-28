import ObjectTypedArray
import ObjectIntegrityOrdinary

/-!
ECMA-262 (2025) §§10.4.5.1 and 10.4.5.15. IsExtensible
uses the ordinary internal method. PreventExtensions first requires
a fixed view with a fixed or shared backing store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Extensibility
open Values

structure Backing where
  fixed : Bool
  shared : Bool
  deriving Repr, Lean.ToExpr

def fixedLength (v : View) (b : Backing) :=
  v.fixed.isSome && (b.fixed || b.shared)

theorem fixed_iff {v : View} {b : Backing} :
    fixedLength v b = true ↔ v.fixed ≠ none ∧ (b.fixed = true ∨ b.shared = true) := by
  rw [fixedLength,Bool.and_eq_true,Bool.or_eq_true]
  cases v.fixed with
  | none =>
    constructor
    · rintro ⟨bad,_⟩;cases bad
    · rintro ⟨bad,_⟩;exact False.elim (bad rfl)
  | some =>
    exact ⟨fun h => ⟨(fun no => by cases no),h.2⟩,fun h => ⟨rfl,h.2⟩⟩

variable {S : Type}

def prevent (w : Witness) (backing : Backing) (h : Heap S) :=
  if fixedLength w.view backing then Integrity.ordinary.prevent h w.id
  else some (.normal false,h)

theorem attempted {h : Heap S} {w : Witness} {o : Object} (node : h.node w.id = some o)
    (b : Backing) : prevent w b h = some (.normal (fixedLength w.view b),
      if fixedLength w.view b then h.setNode w.id (Integrity.close o) else h) := by
  unfold prevent
  cases fixedLength w.view b with
  | false => rfl
  | true =>
    change (do let o ← h.node w.id; pure (Completion.normal true,h.setNode w.id (Integrity.close o))) = _
    rw [node];rfl

theorem succeeded {h : Heap S} {w : Witness} {o : Object} (node : h.node w.id = some o)
    (yes : fixedLength w.view b = true) :
    let t := h.setNode w.id (Integrity.close o)
    prevent w b h = some (.normal true,t) ∧
    Integrity.ordinary.extensible t w.id = some (.normal false,t) := by
  refine ⟨?_,?_⟩
  · rw [attempted node,yes];rfl
  · let t := h.setNode w.id (Integrity.close o)
    change (do let o ← t.node w.id; pure (Completion.normal o.extensible,t)) = _
    rw [show t.node w.id = _ from Heap.node_setNode node (Integrity.close o)];rfl

theorem open_fresh (h : Heap S) (parent : ObjectId) :
    let (i,t) := h.allocate {prototype := some parent}
    h.node i = none ∧ Integrity.ordinary.extensible t i = some (.normal true,t) := by
  let o : Object := {prototype := some parent}
  let pair := h.allocate o
  refine ⟨h.allocate_fresh o,?_⟩
  change (do let q ← pair.2.node pair.1; pure (Completion.normal q.extensible,pair.2)) = _
  rw [show pair.2.node pair.1 = some o from h.node_allocate o];rfl

end JsProof.Objects.TypedArrays.Extensibility
