import JPreservationPropertyCan
import JPreservationGlobalSetup

/-!
A successful DefineOwnProperty is carried into [[Put]] as a fresh
post-state. The Boolean reply is consumed and the state is returned
with an empty completion. Keep this continuation separate from the
proof of the state edit itself.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}


def patch (item : E .t_value) : E .t_descriptor :=
  F.descriptor_intro_6 (F.Some_1 item) F.None_0 F.None_0 F.None_0 F.None_0 F.None_0

structure Update (cfg : Input) (st : St) (cx : Ctx)
    (addr : E .t_object_loc) (key : E .t_string) (item : E .t_value) (throwing : E .t_bool)
    (post : St) : Prop where
  state : StateOK post.val
  item_ok : item.val.ok = true
  mode_ok : throwing.val.ok = true
  exact : ∀ {answer : Out},
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_4 addr key (patch item) throwing) answer) ↔
      answer.val = normalOut post.val yes

theorem on : F.true_0.val = yes := compute_eq (xs := []) r996 rfl rfl

theorem on_normal (s : T) : Normal s yes := .value (.primitive (.boolean true))

theorem on_clean (state : StateOK s) : (normalOut s yes).ok = true :=
  Outcome.clean (.terminated state (.normal (on_normal _)))

theorem on_read {a : E .t_bool}
    (output : (F.out_ter_2 st a).val = normalOut s yes) : st.val = s := by
  exact (Branch.read_bool (b := true) output).1

theorem off_rejected (output : (F.out_ter_2 st F.false_0).val = normalOut s yes) : False := by
  have raw := Branch.read_bool_exact (Branch.read_bool (b := true) output).2
  change op {} "value_prim" [op {} "prim_bool" [F.false_0.val]] = _ at raw
  rw [false_bit,show no = flag false from rfl,Branch.to_value] at raw
  cases raw

theorem read_answer (eq : op {} "ret" [x,y] = answer t v) :
    x = t ∧ y = v := by
  rw [compute_eq (v := answer x y) r486 (node_inputs eq) rfl] at eq
  exact pair_args (T.node.inj eq).2

theorem receiver (ok : addr.val.ok = true) : (F.value_object_1 addr).val = addr.val := by
  change op {} "value_object" [addr.val] = _
  rw [Script.Global.ptr_node ok]
  obtain ⟨i,repr⟩ : ∃ i, addr.val = loc i := Stored.typed addr.property ok
  rw [repr]; rfl

theorem not_primitive (ok : addr.val.ok = true) (a : E .t_prim) :
    (F.value_prim_1 a).val ≠ addr.val := by
  intro eq
  obtain ⟨i,repr⟩ : ∃ i, addr.val = loc i := Stored.typed addr.property ok
  have safe := single_arg (show (op {} "value_prim" [a.val]).ok = true by
    change (F.value_prim_1 a).val.ok = true
    rw [eq]; exact ok)
  obtain ⟨v,raw⟩ : ∃ v, a.val = .val (.primitive v) := Stored.typed a.property safe
  change op {} "value_prim" [a.val] = _ at eq
  rw [compute_eq (v := asVal a.val) r1016 (single_ok safe) rfl,raw,repr] at eq
  cases eq

theorem put_tail (state : StateOK t) (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_put_5" [normalOut t yes]) :
    out.val = normalOut t emptyRV := by
  cases at_spec_object_put_5 run code (quiet_normal rfl state (on_normal _)) with
  | red_spec_object_put_5_return _ next _ token =>
    have raw := Shape.read_slot token.property (on_normal t) state (singleton (unwrap r849 code).2)
    change op {} "out_void" [next.val] = _
    rw [raw.1]
    exact Catch.void_eq state

theorem Update.witness (step : Update cfg st cx addr key val b post) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_4 addr key (patch val) b) (F.out_ter_2 post F.true_0)) :=
  step.exact.mpr (bit_out (b := true) step.state on)

end JsProof.JSCert.Typed.Invariant.Property
