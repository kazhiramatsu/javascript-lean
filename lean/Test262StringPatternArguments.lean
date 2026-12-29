import Test262ArgumentsMethods
import Test262StringPatternTemplateCall

/-! A nullary replacer can read the actual argument array without
formal aliases. Its indices refer to own data in either mode, even
when callee and the iterator are present. A projection is sound
because these callbacks never expose the arguments object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternCallback
open Objects
open Assign (indexKey)
open ArgumentScripts (aliases calleeKey withMethods own_other)

def slot (xs : List Objects.Value) (i : Nat) : Option Objects.Value := do
  guard (decide (xs.length ≤ Arrays.maxLength))
  guard (decide (i < Arrays.maxLength))
  guard (decide (indexKey i ≠ calleeKey))
  Arguments.atIndex xs i

theorem unmapped (xs : List Objects.Value) (strict : Bool) :
    (if strict then [] else aliases 0 [] xs) = [] := by cases strict <;> rfl

def Full (xs : List Objects.Value) (strict : Bool) (f it : ObjectId) :=
  withMethods strict (Arguments.visible 0 xs) f it

theorem full_slot (ok : slot xs i = some v) (strict : Bool) (f it : ObjectId) :
    (Full xs strict f it).own (indexKey i) = some (.fresh v) := by
  obtain ⟨_,small,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,other,found⟩ := Assign.bind_some_iff.mp rest
  have different : indexKey i ≠ Key.symbol 0 := by intro eq;cases eq
  rw [Full,own_other (of_decide_eq_true (GeneratorMeta.guarded other)) different,
    Arguments.initial_index _ _ _ (of_decide_eq_true (GeneratorMeta.guarded small))
      (of_decide_eq_true (GeneratorMeta.guarded valid)),found]
  rfl

theorem get_slot {S : Type} (getters : Calls S) {h : Heap S}
    (ok : slot xs i = some v) (node : h.node a = some (Full xs strict f it)) :
    Get getters h a (indexKey i) (.object a) 1 (.normal v,h) :=
  ⟨_,Search.own node (full_slot ok strict f it),Read.data⟩

theorem after_allocate {S : Type} (getters : Calls S) (h : Heap S)
    (ok : slot xs i = some v) (strict : Bool) (f it : ObjectId) :
    let (a,t) := h.allocate (Full xs strict f it)
    h.node a = none ∧ Get getters t a (indexKey i) (.object a) 1 (.normal v,t) :=
  ⟨h.allocate_fresh (Full xs strict f it),
    get_slot getters ok (h.node_allocate (Full xs strict f it))⟩

end JsProof.Test262.StringPatternCallback
