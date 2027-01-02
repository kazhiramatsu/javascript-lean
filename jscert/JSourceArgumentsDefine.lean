import JSourceArgumentsLayout

/-! The actual nonthrowing define operation is deterministic and updates only the requested own key. -/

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

def ArgObject.define (n : Nat) (word : Values.Text) (desc : Descriptor) :=
  T.node "spec_object_define_own_prop"
    [ArgObject.addr n,units word,(HeapReplay.fields desc).val,no]

theorem ArgObject.request (p : ptr.val = ArgObject.addr n) (k : key.val = units word)
    (d : fields = HeapReplay.fields desc) :
    (F.spec_object_define_own_prop_4 ptr key fields F.false_0).val =
      ArgObject.define n word desc := by
  change op {} "spec_object_define_own_prop" [ptr.val,key.val,fields.val,F.false_0.val] = _
  rw [p,k,d,false_bit]
  exact node_eq r788 (Catch.four_ok (pointer_clean _) (text_clean _)
    (by simp [HeapReplay.fields,T.ok]) (Branch.boolean_clean _))

theorem ArgObject.Layout.write (h : ArgObject.Layout st n o)
    (valid : Values.Text.Valid word) (safe : LiveDescriptor st.val desc)
    (missing : o.own (.string word) = none) :
    Response cfg st cx (ArgObject.define n word desc)
      (normalOut (h.heap.put valid desc).val yes) := by
  let k := HeapReplay.key valid
  let l := pointer n
  let body := F.spec_object_define_own_prop_4 l k (HeapReplay.fields desc) F.false_0
  let done := F.out_ter_2 (h.heap.put valid desc) F.true_0
  have input : body.val = ArgObject.define n word desc := ArgObject.request rfl rfl rfl
  have output : done.val = normalOut (h.heap.put valid desc).val yes :=
    bit_out (h.stored valid safe).2.sound (b:=true) true_bit
  have exact_run : ∀ z, Execution.Derives cfg (.expr st cx body z) ↔ z = done := fun _ =>
    FullDefine.ordinary (entry:=desc) h.heap h.state (h.vacant missing) rfl h.extensible
      valid (by rw [false_bit]; exact Branch.boolean_clean _) rfl
  refine ⟨⟨body,done,input,output,(exact_run _).mpr rfl⟩,?_⟩
  intro e out run code
  have eq : e = body := Subtype.ext (code.trans input.symm)
  rw [eq] at run
  rw [(exact_run _).mp run]
  exact output

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.request
#print axioms JsProof.JSCert.Source.ArgObject.Layout.write
