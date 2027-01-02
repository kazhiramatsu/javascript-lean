import JSourceArgumentsDefine

/-! An Arguments instance occupies the next object address and inherits from the live Object prototype. -/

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

def ArgObject.blank : Object := {prototype := some 61}
def ArgObject.shape := newObject (loc 61) ArgObject.tag
def ArgObject.raw := F.object_new_2 F.prealloc_object_proto_0 F.lit6
def ArgObject.opened (s : T) (n : Nat) := insertObject s n ArgObject.shape

theorem ArgObject.shape_eq : ArgObject.raw.val = ArgObject.shape := by
  have proto : F.prealloc_object_proto_0.val = loc 61 := by
    change op {} "prealloc_object_proto" [] = _
    unfold op
    rfl
  have root : (F.value_object_1 F.prealloc_object_proto_0).val = loc 61 := by
    change op {} "value_object" [F.prealloc_object_proto_0.val] = _
    rw [proto]
    exact compute_eq r1015 (single_ok (by simp [loc,T.ok])) rfl
  have tagEq : F.lit6.val = ArgObject.tag := by
    change op {} "\"Arguments\"" [] = _
    unfold op
    rfl
  change op {} "object_new" [(F.value_object_1 F.prealloc_object_proto_0).val,F.lit6.val] = _
  rw [root,tagEq]
  exact compute_eq r350 (both_ok (by simp [loc,T.ok]) (text_clean _)) rfl

structure ArgObject.Begin (s : T) (n : Nat) : Prop where
  state : StateOK s
  alloc : Allocation s n
  thrower : LiveAccessor s (some 73)

theorem ArgObject.Begin.fresh (h : ArgObject.Begin s n) : Fresh s ArgObject.shape :=
  Fresh.ordinary h.state
    (.inr ⟨61,rfl,(h.state.objects _ (h.alloc.preallocated _ (by decide +kernel))).live⟩) _

theorem ArgObject.Begin.next (h : ArgObject.Begin s n) :
    Allocation (ArgObject.opened s n) (n+1) :=
  (h.alloc.object_alloc ArgObject.shape).2.1

theorem ArgObject.Begin.output (h : ArgObject.Begin s n) : StateOK (ArgObject.opened s n) :=
  h.state.insert_object h.alloc h.fresh

theorem ArgObject.Begin.pair_eq (h : ArgObject.Begin s n) :
    op {} "object_alloc" [s,ArgObject.raw.val] =
      pair (ArgObject.addr n) (ArgObject.opened s n) := by
  rw [ArgObject.shape_eq]
  exact compute_eq r323 (both_ok h.state.clean h.fresh.live.clean)
    (by obtain ⟨m,e,rfl⟩ := h.alloc.layout; rfl)

def ArgObject.Begin.store (h : ArgObject.Begin st.val n) : E .t_state :=
  ⟨ArgObject.opened st.val n,
    .second (has_op (.group4 .object_alloc_2)
      (.cons st.property (.cons ArgObject.raw.property .nil)) h.pair_eq)⟩

theorem ArgObject.Begin.keeps (h : ArgObject.Begin st.val n) : Immutable.Keeps st h.store :=
  ⟨h.output,(object_frame h.alloc ArgObject.shape).later h.state,
    (h.alloc.object_alloc ArgObject.shape).2.2.2.2⟩

theorem ArgObject.Begin.layout (h : ArgObject.Begin st.val n) :
    ArgObject.Layout h.store n ArgObject.blank := by
  refine ⟨h.output,⟨h.output.clean,?_,pointer_clean _,(h.alloc.object_alloc ArgObject.shape).2.2.1,
    h.fresh.live.clean⟩,rfl,h.keeps.later.accessor _ h.thrower⟩
  obtain ⟨m,e,eq⟩ := h.next.layout
  change 0 < (ArgObject.opened st.val n).args.length
  rw [eq]
  exact Nat.zero_lt_succ _

theorem ArgObject.Begin.allocate (h : ArgObject.Begin st.val n) :
    F.sym42 ptr post = F.object_alloc_2 st ArgObject.raw ↔
      ptr = pointer n ∧ post = h.store := by
  constructor
  · intro eq
    have raw := congrArg Subtype.val eq
    change op {} "," [ptr.val,post.val] = op {} "object_alloc" [st.val,ArgObject.raw.val] at raw
    rw [h.pair_eq] at raw
    obtain ⟨a,b⟩ := pair_args (unwrap r42 raw).2
    exact ⟨Subtype.ext a,Subtype.ext b⟩
  · rintro ⟨rfl,rfl⟩
    apply Subtype.ext
    change op {} "," [ArgObject.addr n,ArgObject.opened st.val n] = _
    exact (node_eq r42 (both_ok (pointer_clean _) h.output.clean)).trans h.pair_eq.symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.shape_eq
#print axioms JsProof.JSCert.Source.ArgObject.Begin.fresh
#print axioms JsProof.JSCert.Source.ArgObject.Begin.next
#print axioms JsProof.JSCert.Source.ArgObject.Begin.output
#print axioms JsProof.JSCert.Source.ArgObject.Begin.pair_eq
#print axioms JsProof.JSCert.Source.ArgObject.Begin.keeps
#print axioms JsProof.JSCert.Source.ArgObject.Begin.layout
#print axioms JsProof.JSCert.Source.ArgObject.Begin.allocate
