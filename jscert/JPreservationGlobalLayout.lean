import JPreservationGlobalSelect
import JPreservationProgramFinish

/-!
A finite chain of ordinary objects on which a property is absent. Every
hop is a concrete global heap lookup. The relation is independent of the
execution judgment and the required methods are explicit hypotheses.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


abbrev KeyText := List Nat
abbrev Key := E .t_string
abbrev Ptr := E .t_object_loc
abbrev Getter := E (.reply .t_full_descriptor)
abbrev GetRequest := E (.request .t_full_descriptor)
abbrev Expression := E .t_ext_expr

def missing := atom "full_descriptor_undef"
def getter (s : T) := answer s missing

structure DescriptorAt (s l : T) (k : KeyText) (d : Option Objects.Descriptor) : Prop where
  valid : l.ok = true
  object : ∃ a : Objects.Object, (getObj s l).atN 0 = .obj a ∧ a.own (.string k) = d
  getOwn : slot (getObj s l) "object_get_own_prop_" = atom "builtin_get_own_prop_default"

structure Vacant (s l : T) (k : KeyText) : Prop extends DescriptorAt s l k none where
  get : slot (getObj s l) "object_get_prop_" = atom "builtin_get_prop_default"

inductive ChainMiss (s : T) (k : KeyText) : T → Prop where
  | root {l} (here : Vacant s l k) (stop : slot (getObj s l) "object_proto_" = nullV) :
      ChainMiss s k l
  | next {l} {i : Nat} (here : Vacant s l k)
      (hop : slot (getObj s l) "object_proto_" = loc i)
      (rest : ChainMiss s k (loc i)) : ChainMiss s k l

variable {s l m v w x y : T} {k : KeyText}

theorem ChainMiss.here (chain : ChainMiss s k l) : Vacant s l k := by
  cases chain <;> assumption

theorem null_unbound (state : StateOK s) : getObj s nullV = .fault "dangling" := by
  obtain ⟨n,allocation⟩ := state.allocation
  have unbound : ¬Bound (s.atN 0) nullV := by
    intro bound
    rcases allocation.objectKeys _ bound with ⟨_,_,h⟩ | ⟨_,_,_,h⟩ <;> cases h
  exact getKey_missing unbound _

theorem quiet {x : T} (none : outAt x = absent) : ¬Routing.Bypass x := by
  rintro ⟨_,someOut,_⟩
  exact (by decide : ("None" : String) ≠ "Some") (T.node.inj (none.symm.trans someOut)).1

theorem quiet_normal (seen : outAt x = present (normalOut s v)) (state : StateOK s)
    (value : Normal s v) : ¬Routing.Bypass x := by
  rintro ⟨o,found,abrupt⟩
  have same := singleton (T.node.inj (found.symm.trans seen)).2
  have h : op {} "abort" [o.val] = yes := abrupt
  have ok : (normalOut s v).ok = true := Outcome.clean (.terminated state (.normal value))
  rw [same,compute_eq (v := no) r74 (single_ok ok) rfl] at h
  cases h

theorem tested {tag : String} {xs : List T} {a b : T}
    (rt : route tag xs.length = some (tag,xs.length,"compute"))
    (act : compute {} tag xs = some (flag (a == b))) :
    op {} tag xs = yes ↔ xs.all T.ok = true ∧ b = a := by
  constructor
  · intro observed
    have ok := inputs (show (op {} tag xs).ok = true by rw [observed]; exact Branch.boolean_clean true)
    have val := (compute_eq rt ok act).symm.trans observed
    refine ⟨ok,Eq.symm ((T.beq_iff _ _).mp ?_)⟩
    cases e : a == b
    · rw [e] at val
      cases val
    · rfl
  · rintro ⟨ok,rfl⟩
    rw [compute_eq rt ok act,(T.beq_iff _ _).mpr rfl]
    rfl

theorem method (m s l v : T) : op {} "object_method" [m,s,l,v] = yes ↔
    [m,s,l,v].all T.ok = true ∧ v = slot (getObj s l) m.tag :=
  tested r349 rfl

theorem proto (s l v : T) : op {} "object_proto" [s,l,v] = yes ↔
    [s,l,v].all T.ok = true ∧ v = slot (getObj s l) "object_proto_" :=
  tested r357 rfl

set_option backward.match.sparseCases true in
private theorem probe_eq (s l : T) (u : KeyText) (x : T) :
    heapOps "object_property" [s,l,units u,x] =
      (match (getObj s l).atN 0 with
       | .obj o => some (flag (opt T.attr (o.own (.string u)) == x))
       | _ => some no) := by rfl

theorem DescriptorAt.probe {d} (here : DescriptorAt s l k d) (v : T) :
    op {} "object_property" [s,l,units k,v] = yes ↔
    [s,l,units k,v].all T.ok = true ∧ v = opt T.attr d := by
  apply tested r356
  obtain ⟨o,repr,miss⟩ := here.object
  rw [compute,probe_eq,repr]
  change some (flag (opt T.attr (o.own (.string k)) == v)) = _
  rw [miss]

theorem text_clean (u : KeyText) : (units u).ok = true := by simp [units,T.ok]
theorem atom_clean (k : String) : (atom k).ok = true := by simp [atom,T.ok]
theorem missing_clean : missing.ok = true := atom_clean _
theorem answer_clean (state : StateOK s) : (getter s).ok = true := by
  simp [getter,answer,T.ok,state.clean,missing_clean]

theorem read_ret (h : op {} "ret" [x,y] = getter s) : x = s ∧ y = missing := by
  rw [compute_eq (v := answer x y) r486 (node_inputs h) rfl] at h
  exact pair_args (T.node.inj h).2

theorem emit_ret (state : StateOK s) : op {} "dret" [s,missing] = getter s :=
  compute_eq r175 (both_ok state.clean missing_clean) rfl

theorem missing_node : F.full_descriptor_undef_0.val = missing :=
  node_eq (xs := []) r288 rfl

theorem ptr_node (h : x.ok = true) : op {} "value_object" [x] = asVal x :=
  compute_eq r1015 (single_ok h) rfl

theorem ptr_read (eq : op {} "value_object" [x] = v) (clean : v.ok = true)
    (unique : UniqueRaw v) : x = v := by
  have good := single_arg (show (op {} "value_object" [x]).ok = true by rw [eq]; exact clean)
  rw [ptr_node good] at eq
  cases x with
  | z i => exact False.elim (unique i eq.symm)
  | _ => exact eq

end JsProof.JSCert.Typed.Invariant.Script.Global
