import ObjectBufferDispatch
import ObjectReflectOrdinary
import ObjectDefineProperties

/-!
Object.getOwnPropertyDescriptor returns an object with a callable get field.
Object.defineProperties collects and commits it before a separate brand check can throw.
Id 5 denotes that descriptor object and id 6 the one-property argument object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers
open JsProof.Values

def described (k : Accessor) (b : Option Slots) :=
  ((realm k b false).allocate (Reflection.Trap.descriptor 0 (.full accessor))).2

def extract (k : Accessor) (b : Option Slots) : Option (Outcome (Option Slots) Value) := do
  let (.normal (.object d),h) ←
    Reflection.ordinary 0 (dispatch k) (realm k b false) 2 (.own k.key) | none
  get (dispatch k) h d Properties.Field.getter.key (.object d) 2

theorem extracted (k : Accessor) (b : Option Slots) :
    Reflection.Performed 0 (dispatch k) (realm k b false) 2 (.own k.key)
      (.normal (.object 5),described k b) ∧
    Get (dispatch k) (described k b) 5 Properties.Field.getter.key (.object 5) 2
      (.normal (.object 1),described k b) ∧
    extract k b = some (.normal (.object 1),described k b) := by
  have own : Reflection.ordinary 0 (dispatch k) (realm k b false) 2 (.own k.key) =
      some (.normal (.object 5),described k b) := by cases k <;> rfl
  refine ⟨Reflection.performed_iff.mp own, get_iff.mpr ?_, ?_⟩
  · rfl
  · rw [extract,own]; rfl

def hooks (k : Accessor) : Properties.Hooks (Option Slots) :=
  ⟨dispatch k, fun _ id => id == 1⟩

def packet (k : Accessor) (h : Heap (Option Slots)) : Heap (Option Slots) :=
  (h.allocate {prototype := some 0, properties := [(k.key,.fresh (.object 5))]}).2

def transplant (k : Accessor) (h : Heap (Option Slots)) :=
  Properties.defineProperties (hooks k) (packet k h) 2 4 6

def installed (k : Accessor) (b : Option Slots) :=
  (packet k (described k b)).setNode 4
    {prototype := some 3, properties := [(k.key,accessor)]}

theorem copied (k : Accessor) (b : Option Slots) :
    transplant k (described k b) = some (.normal (.object 4),installed k b) := by
  cases k <;> rfl

theorem after_copy (k : Accessor) (b : Option Slots) :
    Properties.DefinesMany (hooks k) (packet k (described k b)) 2 4 6
      (.normal (.object 4),installed k b) ∧
    Search (installed k b) 4 k.key 2 (some ⟨4,accessor⟩) ∧
    lookup k (installed k b) 4 = some (inspect k b,installed k b) := by
  have hit : search (installed k b) 4 k.key 2 = some (some ⟨4,accessor⟩) := by
    cases k <;> rfl
  exact ⟨Properties.defineProperties_iff.mp (copied k b),search_iff.mpr hit,
    (selected (k := k) hit).2.1⟩

theorem copy_fails_at_get {k : Accessor} {b : Option Slots} (bad : matchesBrand k b = false) :
    transplant k (described k b) = some (.normal (.object 4),installed k b) ∧
    lookup k (installed k b) 4 = some (.typeError,installed k b) ∧
    (installed k b).extra = b := by
  refine ⟨copied k b,?_,rfl⟩
  rw [(after_copy k b).2.2,rejected.mpr bad]

end JsProof.Objects.Buffers
