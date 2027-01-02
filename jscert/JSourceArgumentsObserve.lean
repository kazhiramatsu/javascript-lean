import JSourceArgumentsCreate

/-! Read back length, all actual values, and the two restricted names through the concrete heap. -/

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

def ArgObject.Contents (s : T) (n : Nat) (vs : List Flow.Val) : Prop :=
  getObj s (ArgObject.addr n) = record (ArgObject.complete vs) ArgObject.tag nilV

theorem ArgObject.Layout.contents (h : ArgObject.Layout st n (ArgObject.complete vs)) :
    ArgObject.Contents st.val n vs := h.heap.found

theorem ArgObject.Contents.edited (h : ArgObject.Contents s n vs) (edit : Local.Edited s t l x) :
    ArgObject.Contents t n vs := (edit.read _).trans h

theorem ArgObject.Contents.get (h : ArgObject.Contents s n vs) (q : Objects.Key) :
    Property.readOwn s (ArgObject.addr n) q = (ArgObject.complete vs).own q := by
  unfold Property.readOwn
  rw [show getObj s (ArgObject.addr n) = _ from h]
  rfl

theorem ArgObject.Contents.read (h : ArgObject.Contents s n vs) :
    let own := Property.readOwn s (ArgObject.addr n)
    own (.string StringBox.name) = some (ArgObject.size vs.length) ∧
    own (.string ArgObject.caller) = some Accessor.restricted ∧
    own (.string ArgObject.callee) = some Accessor.restricted ∧
    ∀ i v, vs[i]? = some v →
      own (.string (ByteIndex.digits i)) = some (.fresh v) := by
  intro own
  have read : ∀ q, own q = (ArgObject.locked (ArgObject.indexed vs)).own q := h.get
  obtain ⟨caller,callee,kept⟩ := ArgObject.locked_own (ArgObject.indexed vs)
  refine ⟨?_,(read _).trans caller,(read _).trans callee,?_⟩
  · rw [read,kept _ (by decide) (by decide)]
    exact (ArgObject.visible vs).1
  · intro i v hit
    have within : i < vs.length := List.getElem?_eq_some_iff.mp hit |>.choose
    have eq : v = ArgObject.atIndex vs i := Option.some.inj (hit.symm.trans (ArgObject.at_some within))
    have a : Objects.Key.string (ByteIndex.digits i) ≠ .string ArgObject.caller :=
      Ne.symm (ArgObject.nondigit (by decide : 57 < 99) _)
    have b : Objects.Key.string (ByteIndex.digits i) ≠ .string ArgObject.callee :=
      Ne.symm (ArgObject.nondigit (by decide : 57 < 99) _)
    rw [read,kept _ a b,eq]
    exact ArgObject.filled within

theorem ArgObject.Contents.extra (h : ArgObject.Contents s n vs) (outside : vs.length ≤ i) :
    Property.readOwn s (ArgObject.addr n) (.string (ByteIndex.digits i)) = none := by
  have keys : ∀ j, j < vs.length →
      Objects.Key.string (ByteIndex.digits i) ≠ .string (ByteIndex.digits j) :=
    fun j less => ArgObject.distinct_keys (by omega)
  rw [h.get,ArgObject.complete]
  have a : Objects.Key.string (ByteIndex.digits i) ≠ .string ArgObject.caller :=
    Ne.symm (ArgObject.nondigit (by decide : 57 < 99) _)
  have b : Objects.Key.string (ByteIndex.digits i) ≠ .string ArgObject.callee :=
    Ne.symm (ArgObject.nondigit (by decide : 57 < 99) _)
  rw [(ArgObject.locked_own _).2.2 _ a b,ArgObject.indexed,ArgObject.unchanged keys]
  unfold ArgObject.sized StringBox.name
  rw [Object.own_put_other _ (Ne.symm (ArgObject.nondigit (by decide : 57 < 108) i))]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Layout.contents
#print axioms JsProof.JSCert.Source.ArgObject.Contents.edited
#print axioms JsProof.JSCert.Source.ArgObject.Contents.get
#print axioms JsProof.JSCert.Source.ArgObject.Contents.read
#print axioms JsProof.JSCert.Source.ArgObject.Contents.extra
