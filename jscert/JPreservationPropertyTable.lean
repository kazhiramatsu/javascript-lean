import JPreservationPropertySeed
import JPreservationLocalEvalRoot

/-!
Stable observation of the root environment of non-strict direct eval.
All slots are preserved, including the global object's prototype and
its default internal methods. Its property table is allowed to change.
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

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Script
open Script.Global (arguments spelling globalLoc globalEnv_clean OrdinaryHas Vacant ChainMiss)

def root := Global.addressOf 21
def caller := Global.entry false

structure Table (st : St) : Prop where
  state : StateOK st.val
  context : Context st.val caller.val
  slots : ∀ k, slot (getObj st.val root.val) k = slot (getObj initial (loc 21)) k
  proto : getObj st.val (loc 61) = getObj initial (loc 61)
  absent : readOwn st.val root.val (.string arguments) = none

theorem vacant_read (h : Vacant s l word) :
    readOwn s l (.string word) = none := by
  obtain ⟨o,found,missing⟩ := h.object
  unfold readOwn
  rw [found]; exact missing

theorem Table.start : Table F.state_initial_0 := by
  refine ⟨initial_typed_state,Global.entry_context false,?_,?_,?_⟩
  · intro k; exact congrArg (fun s => slot (getObj s root.val) k) state_projection
  · exact congrArg (fun s => getObj s (loc 61)) state_projection
  · exact vacant_read Global.initial_miss.1.here

theorem Table.after (h : Table st) (f : Frame st post root word) (safe : word ≠ arguments) :
    Table post :=
  ⟨f.state,h.context.later f.later,fun k => (f.slots k).trans (h.slots k),
    (f.elsewhere (loc 61) (by change loc 61 ≠ loc 21; intro eq; cases eq)).trans h.proto,
    (f.others (.string arguments) (by intro e; exact safe (Objects.Key.string.inj e.symm))).trans h.absent⟩

theorem initial_methods :
    (slot (getObj initial (loc 21)) "object_get_" == atom "builtin_get_default") &&
    (slot (getObj initial (loc 21)) "object_can_put_" == atom "builtin_can_put_default") &&
    (slot (getObj initial (loc 21)) "object_put_" == atom "builtin_put_default") &&
    (slot (getObj initial (loc 21)) "object_define_own_prop_" == atom "builtin_define_own_prop_default") &&
    (slot (getObj initial (loc 21)) "object_extensible_" == yes) := by
  decide +kernel

theorem Table.readable (h : Table st) : Readable st root := by
  have checked := initial_methods
  simp only [Bool.and_eq_true,T.beq_iff] at checked
  have init := Global.initial_miss
  rw [state_projection] at init
  refine ⟨(h.slots _).trans checked.1.1.1.1,(h.slots _).trans init.1.here.get,?_⟩
  exact (h.slots _).trans init.2

theorem Table.heap (h : Table st) : ∃ obj c m, HeapReplay.Ready st root obj c m ∧
    Ordinary obj c m ∧ obj.extensible = true := by
  obtain ⟨n,a⟩ := h.state.allocation
  have live := (h.state.objects _ (a.preallocated 21 (by decide))).live
  have clean := live.clean
  obtain ⟨obj,c,m,found,_,_⟩ := live
  change getObj st.val root.val = record obj c m at found
  have atHeap : 0 < st.val.args.length := by
    obtain ⟨o,e,shape⟩ := a.layout
    rw [shape]; exact Nat.zero_lt_succ _
  have ok : (record obj c m).ok = true := by rw [← found]; exact clean
  refine ⟨obj,c,m,⟨h.state.clean,atHeap,by simp [root,Global.addressOf,loc,T.ok],found,ok⟩,?_⟩
  have checked := initial_methods
  simp only [Bool.and_eq_true,T.beq_iff] at checked
  have init := Global.initial_miss
  rw [state_projection] at init
  have same (k) : slot (record obj c m) k = slot (getObj initial (loc 21)) k := by rw [← found, h.slots]
  refine ⟨⟨(same _).trans init.1.here.getOwn,(same _).trans checked.1.1.1.2,
    (same _).trans checked.1.1.2,(same _).trans checked.1.2⟩,?_⟩
  have flagOk : flag obj.extensible = yes := (same "object_extensible_").trans checked.2
  cases eq : obj.extensible <;> rw [eq] at flagOk <;> first | rfl | cases flagOk

end JsProof.JSCert.Typed.Invariant.Property
