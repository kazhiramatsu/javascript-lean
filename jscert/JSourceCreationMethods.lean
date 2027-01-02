import JSourceBindingPlace

/-! The function's special Get method does not override GetOwnProperty,
GetProperty or DefineOwnProperty. Prove the three default lookups through
the actual slot-table rewrites of JsPrettyRules.v 3100–3105. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

theorem keep_key (key : String) (fallback : T) (h : Keyed x) {name : String}
    (different : key ≠ name) (v : T) :
    getKey ((setSlot x name v).atN 2) (atom key) fallback =
      getKey (x.atN 2) (atom key) fallback := by
  obtain ⟨a,c,m,rfl,u⟩ := h
  let b := removeKey m (atom name)
  let cmp := fun (x y : T) => decide ((x.atN 0).tag ≤ (y.atN 0).tag)
  let xs := (putKey m (atom name) v).args
  change getKey ((if slot (record a c b) name == v then record a c b
    else record a c (ls (xs.mergeSort cmp))).atN 2) (atom key) fallback = getKey m _ _
  have ne : atom key ≠ atom name := fun eq => different (T.node.inj eq).1
  split
  · change getKey b (atom key) _ = _
    apply getKey_preserved (u.remove _)
    intro p hp
    rw [remove_member]
    exact and_iff_left_of_imp fun _ eq => ne (hp.symm.trans eq)
  · let r := ls (xs.mergeSort cmp)
    have perm : r.args.Perm xs := List.mergeSort_perm xs cmp
    have uniq : UniqueKeys r := (perm.map Heap.first).nodup_iff.mpr (u.put (atom name) v)
    have eq : getKey r (atom key) fallback =
        getKey (putKey m (atom name) v) (atom key) fallback :=
      getKey_preserved uniq (fun _ _ => perm.mem_iff) _
    exact eq.trans (getKey_other u ne _ _)

theorem keep_keys (key : String) (fallback : T) (h : Keyed x) (updates : List (String × T))
    (different : key ∉ updates.map Prod.fst) :
    getKey ((setSlots x updates).atN 2) (atom key) fallback =
      getKey (x.atN 2) (atom key) fallback := by
  induction updates generalizing x with
  | nil => rfl
  | cons p tail ih =>
    have ne : key ≠ p.1 := fun e => different (e.symm ▸ List.Mem.head _)
    have away : key ∉ tail.map Prod.fst := fun mem => different (.tail _ mem)
    exact (ih (h.update p.1 p.2).1 away).trans (keep_key key fallback h ne _)

def installedKeys :=
  ["object_get_", "object_construct_", "object_call_", "object_has_instance_",
   "object_scope_", "object_formal_parameters_", "object_code_", "object_target_function_",
   "object_bound_this_", "object_bound_args_", "object_parameter_map_"]

theorem default_key (key : String) (fallback : T) (absentKey : key ∉ installedKeys)
    (outer : scope.val.ok = true) (clean : source.val.ok = true) :
    getKey ((Binding.closure scope cmds source).val.atN 2) (atom key) fallback = fallback := by
  have a : key ≠ "object_get_" := fun e => absentKey (e.symm ▸ List.Mem.head _)
  have b : key ∉ Binding.calls.map Prod.fst := by
    simp only [Binding.calls,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at *
    simp only [installedKeys,List.mem_cons] at absentKey
    intro hit
    rcases hit with hit|hit|hit <;> simp [hit] at absentKey
  have c : key ∉ (Binding.details scope.val ArgObject.formal.val
      (Binding.functionBody cmds source).val).map Prod.fst := by
    intro hit
    apply absentKey
    exact .tail _ (.tail _ (.tail _ (.tail _ hit)))
  have valid : ArgObject.formal.val.ok = true := ArgObject.formal_eq.symm ▸ Binding.names_ok
  rw [Binding.closure,Binding.seed_eq outer valid (Binding.function_ok cmds clean),
    keep_keys key fallback Binding.callable_ok.2 _ c,Binding.callable_eq,
    keep_keys key fallback Binding.getter_ok.2 _ b,Binding.getter_eq,
    keep_key key fallback Binding.base_ok.2 a,Binding.base_eq]
  rfl

structure Defaults (m : T) : Prop where
  own : getKey m (atom "object_get_own_prop_") (atom "builtin_get_own_prop_default") =
    atom "builtin_get_own_prop_default"
  property : getKey m (atom "object_get_prop_") (atom "builtin_get_prop_default") =
    atom "builtin_get_prop_default"
  define : getKey m (atom "object_define_own_prop_") (atom "builtin_define_own_prop_default") =
    atom "builtin_define_own_prop_default"

theorem defaults (cmds : List Param.Command) (outer : scope.val.ok = true)
    (clean : source.val.ok = true) :
    Defaults ((Binding.closure scope cmds source).val.atN 2) := by
  constructor <;> exact default_key _ _ (by decide +kernel) outer clean

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.keep_key
#print axioms JsProof.JSCert.Source.Creation.keep_keys
#print axioms JsProof.JSCert.Source.Creation.default_key
#print axioms JsProof.JSCert.Source.Creation.defaults
