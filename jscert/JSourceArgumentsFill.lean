import JSourceArgumentsItem

/-! Describe the final indexed own properties in closed form. Earlier entries cannot shadow the next key. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

variable {mapPtr : E .t_object_loc} {sub : E (.seq .t_string)}
  {given : E (.seq .t_value)} {chain : E (.seq .t_env_loc)}

def ArgObject.atIndex (vs : List Flow.Val) (i : Nat) := vs[i]?.getD .undef

def ArgObject.add (o : Object) (vs : List Flow.Val) (i : Nat) :=
  o.put (.string (ByteIndex.digits i)) (.fresh (ArgObject.atIndex vs i))

def ArgObject.fill (vs : List Flow.Val) : Nat → Object → Object
  | 0, o => o
  | i+1, o => ArgObject.fill vs i (ArgObject.add o vs i)

def ArgObject.Free (o : Object) (count : Nat) : Prop :=
  ∀ i, i < count → o.own (.string (ByteIndex.digits i)) = none

theorem ArgObject.at_some (within : i < vs.length) :
    vs[i]? = some (ArgObject.atIndex vs i) := by
  unfold ArgObject.atIndex
  rw [List.getElem?_eq_getElem within]
  rfl

theorem ArgObject.add_free (vs : List Flow.Val) (free : ArgObject.Free o (i+1)) :
    ArgObject.Free (ArgObject.add o vs i) i := by
  intro j before
  unfold ArgObject.add
  rw [Object.own_put_other _ (ArgObject.distinct_keys (Nat.ne_of_lt before))]
  exact free j (Nat.lt_succ_of_lt before)

theorem ArgObject.unchanged {q : Objects.Key}
    (outside : ∀ i, i < count → q ≠ .string (ByteIndex.digits i)) :
    (ArgObject.fill vs count o).own q = o.own q := by
  induction count generalizing o with
  | zero => rfl
  | succ i ih =>
    rw [ArgObject.fill,ih (fun j lt => outside j (Nat.lt_succ_of_lt lt)),ArgObject.add]
    exact Object.own_put_other _ (outside _ (Nat.lt_succ_self _)) _

theorem ArgObject.filled (within : i < count) :
    (ArgObject.fill vs count o).own (.string (ByteIndex.digits i)) =
      some (.fresh (ArgObject.atIndex vs i)) := by
  induction count generalizing o with
  | zero => exact False.elim (Nat.not_lt_zero _ within)
  | succ k ih =>
    rw [ArgObject.fill]
    by_cases last : i = k
    · subst k
      rw [ArgObject.unchanged (fun j lt => ArgObject.distinct_keys (Ne.symm (Nat.ne_of_lt lt)))]
      exact Object.own_put _ _ _
    · exact ih (by omega)

theorem ArgObject.sized_free (count : Nat) :
    ArgObject.Free (ArgObject.sized count) count := by
  intro i _
  unfold ArgObject.sized StringBox.name
  rw [Object.own_put_other _ (Ne.symm (ArgObject.nondigit (by decide : 57 < 108) i))]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.at_some
#print axioms JsProof.JSCert.Source.ArgObject.add_free
#print axioms JsProof.JSCert.Source.ArgObject.unchanged
#print axioms JsProof.JSCert.Source.ArgObject.filled
#print axioms JsProof.JSCert.Source.ArgObject.sized_free
