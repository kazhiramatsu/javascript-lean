import JSourceArgumentsFill

/-! Run the whole descending map, including a final negative iteration and an empty alias list. -/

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

theorem ArgObject.Inputs.sweep (h : ArgObject.Inputs names args scope)
    (layout : ArgObject.Layout st n o) (live : Formal.Values st.val vs)
    (actual : args.val = Formal.argv vs) (upto : count ≤ vs.length)
    (formatted : ArgObject.Formats count) (free : ArgObject.Free o count) :
    ∃ post : E .t_state, ArgObject.Layout post n (ArgObject.fill vs count o) ∧
      Immutable.Keeps st post ∧ Response cfg st cx (ArgObject.loop n j count names args scope)
        (normalOut post.val emptyRV) := by
  induction count generalizing st o with
  | zero =>
    exact ⟨st,layout,⟨layout.state,.refl _,rfl⟩,h.stop layout.state⟩
  | succ i ih =>
    have less : i < vs.length := upto
    let v := ArgObject.atIndex vs i
    have someVal : vs[i]? = some v := ArgObject.at_some less
    have hit : args.val.args[i]? = some (.val v) := by
      rw [actual]
      change (vs.map T.val)[i]? = _
      rw [List.getElem?_map,someVal]
      rfl
    have item := live v (List.mem_of_getElem? someVal)
    have valid := NumberInput.valid i
    have safe : LiveDescriptor st.val (.fresh v) := item.linked
    have write := layout.write (cfg:=cfg) (cx:=cx) valid safe (free _ (Nat.lt_succ_self i))
    obtain ⟨memory,keep⟩ := layout.stored valid safe
    have shape : ArgObject.Layout (layout.heap.put valid (.fresh v)) n (ArgObject.add o vs i) :=
      memory
    obtain ⟨last,ready,frames,tail⟩ := ih shape (live.later keep.later)
      (Nat.le_of_lt less) (fun _ before => formatted _ (Nat.lt_succ_of_lt before))
      (ArgObject.add_free vs free)
    exact ⟨last,ready,keep.trans frames,
      h.item memory.state item hit (formatted _ (Nat.lt_succ_self i)) write tail⟩

def ArgObject.indexed (vs : List Flow.Val) :=
  ArgObject.fill vs vs.length (ArgObject.sized vs.length)

theorem ArgObject.visible (vs : List Flow.Val) :
    (ArgObject.indexed vs).own (.string StringBox.name) = some (ArgObject.size vs.length) ∧
      (ArgObject.indexed vs).own (.string ArgObject.caller) = none ∧
      (ArgObject.indexed vs).own (.string ArgObject.callee) = none := by
  have length : ∀ i, i < vs.length → Objects.Key.string StringBox.name ≠ .string (ByteIndex.digits i) :=
    fun i _ => ArgObject.nondigit (by decide : 57 < 108) i
  have caller : ∀ i, i < vs.length → Objects.Key.string ArgObject.caller ≠ .string (ByteIndex.digits i) :=
    fun i _ => ArgObject.nondigit (by decide : 57 < 99) i
  have callee : ∀ i, i < vs.length → Objects.Key.string ArgObject.callee ≠ .string (ByteIndex.digits i) :=
    fun i _ => ArgObject.nondigit (by decide : 57 < 99) i
  unfold ArgObject.indexed
  rw [ArgObject.unchanged length,ArgObject.unchanged caller,ArgObject.unchanged callee]
  exact ⟨Object.own_put _ _ _,rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.sweep
#print axioms JsProof.JSCert.Source.ArgObject.visible
