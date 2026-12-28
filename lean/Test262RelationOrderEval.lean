import Test262RelationOrderTerms

/-!
§13.10.1. GetValue of the left reference is complete before the right expression starts. The last rule threads the final store into operator dispatch, retaining the first value even when the same identifier is rebound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects

def binary (h : Store) (expr : Binary) : Option (Outcome State Bool) := do
  let left ← term h expr.left
  Outcome.bind left fun old s => do
    let right ← term s expr.right
    Outcome.bind right fun value t => operate t old value expr.op

inductive Evaluated (h : Store) (b : Binary) : Outcome State Bool → Prop where
  | leftType : term h b.left = some (.typeError,s) → Evaluated h b (.typeError,s)
  | leftThrow : term h b.left = some (.throwValue e,s) → Evaluated h b (.throwValue e,s)
  | rightType : term h b.left = some (.normal old,s) →
      term s b.right = some (.typeError,t) → Evaluated h b (.typeError,t)
  | rightThrow : term h b.left = some (.normal old,s) →
      term s b.right = some (.throwValue e,t) → Evaluated h b (.throwValue e,t)
  | applied : term h b.left = some (.normal old,s) →
      term s b.right = some (.normal value,t) →
      Operated t old value b.op out → Evaluated h b out

variable {h s t : Store} {b : Binary} {old value e : V} {out : Outcome State Bool}

theorem left_abrupt (first : term h b.left = some (.throwValue e,s)) :
    binary h b = some (.throwValue e,s) := by
  rw [binary,first]; rfl

theorem right_abrupt (first : term h b.left = some (.normal old,s))
    (second : term s b.right = some (.throwValue e,t)) :
    binary h b = some (.throwValue e,t) := by
  simp only [binary,first,Option.bind_eq_bind,Option.bind_some,Outcome.bind,second]

theorem retained (first : term h b.left = some (.normal old,s))
    (second : term s b.right = some (.normal value,t)) :
    binary h b = operate t old value b.op := by
  simp only [binary,first,Option.bind_eq_bind,Option.bind_some,Outcome.bind,second]

theorem binary_iff : binary h b = some out ↔ Evaluated h b out := by
  constructor
  · intro ok
    cases first : term h b.left with
    | none => rw [binary,first] at ok; cases ok
    | some left =>
      obtain ⟨r,s⟩ := left
      cases r with
      | typeError => rw [binary,first] at ok; cases ok; exact .leftType first
      | throwValue v => rw [left_abrupt first] at ok; cases ok; exact .leftThrow first
      | normal old =>
        cases second : term s b.right with
        | none =>
          simp only [binary,first,Option.bind_eq_bind,Option.bind_some,Outcome.bind,second] at ok
          cases ok
        | some right =>
          obtain ⟨r,t⟩ := right
          cases r with
          | typeError =>
            simp only [binary,first,Option.bind_eq_bind,Option.bind_some,Outcome.bind,second] at ok
            cases ok
            exact .rightType first second
          | throwValue e =>
            rw [right_abrupt first second] at ok
            cases ok
            exact .rightThrow first second
          | normal value =>
            rw [retained first second] at ok
            exact .applied first second (operate_iff.mp ok)
  · intro proven
    cases proven with
    | leftType first => rw [binary,first]; rfl
    | leftThrow first => exact left_abrupt first
    | rightType first second =>
      simp only [binary,first,Option.bind_eq_bind,Option.bind_some,Outcome.bind,second]
    | rightThrow first second => exact right_abrupt first second
    | applied first second applied => rw [retained first second]; exact operate_iff.mpr applied

theorem overwrite {name : String} {expr tail : Atom} {op : Operator} {newValue : V}
    (global : root name = none) (allowed : localName name = true)
    (saved : lookup h name = some old)
    (writeValue : atom h expr = some (.normal newValue,s)) (present : (lookup s name).isSome)
    (right : atom (bind s name newValue) tail = some (.normal value,t)) :
    binary h ⟨.atom (.name name),op,.assign name expr tail⟩ = operate t old value op := by
  apply retained (old := old) (s := h) (value := value) (t := t)
  · simp only [term,atom,reference,global,allowed,ite_true,saved]
  · exact (assigned writeValue (by rw [present,Bool.or_true])).trans right

theorem suppressed {name : String} {op : Operator} {rhs : Term}
    (global : root name = none) (known : localName name = true)
    (absent : lookup h name = none) :
    binary h ⟨.atom (.name name),op,rhs⟩ =
      some (.throwValue (.object h.nodes.length),(throwing h 17).2) := by
  exact left_abrupt (unbound global known absent)

end JsProof.Test262.RelationOrder
