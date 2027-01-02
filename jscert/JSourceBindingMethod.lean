import JSourceBindingDecl

/-! Read-after-write for internal slots whose default is None.  The
association list may be reordered by setSlot.  Unique keys make that
permutation irrelevant, including when a default value is omitted. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}

def OptionalSlot (key : String) :=
  ∀ o c m, slot (record o c m) key = getKey m (atom key)

variable {key : String} {x : T}

theorem OptionalSlot.update (q : OptionalSlot key) (h : Keyed x) (k : String) (v : T) :
    slot (setSlot x k v) key = if k = key then v else slot x key := by
  obtain ⟨a,c,m,rfl,u⟩ := h
  let b := removeKey m (atom k)
  let cmp := fun (x y : T) => decide ((x.atN 0).tag ≤ (y.atN 0).tag)
  let xs := (putKey m (atom k) v).args
  change slot (if slot (record a c b) k == v then record a c b
    else record a c (ls (xs.mergeSort cmp))) key = _
  split
  next eq =>
    split
    next same => exact (T.beq_iff _ _).mp (same ▸ eq)
    next ne =>
      rw [q,q]
      apply getKey_preserved (u.remove _)
      intro p hp
      rw [remove_member]
      exact and_iff_left_of_imp fun _ e => ne (by
        have he := e.symm.trans hp
        simp only [atom,T.node.injEq] at he
        exact he.1)
  next =>
    let r := ls (xs.mergeSort cmp)
    have perm : r.args.Perm xs := List.mergeSort_perm xs cmp
    have uniq : UniqueKeys r := (perm.map Heap.first).nodup_iff.mpr (u.put (atom k) v)
    have eq : getKey r (atom key) = getKey (putKey m (atom k) v) (atom key) :=
      getKey_preserved uniq (fun _ _ => perm.mem_iff) _
    rw [q,q,eq]
    split
    next same =>
      rw [same]
      exact getKey_put _ _ _ _
    next ne =>
      apply getKey_other u
      intro he
      simp only [atom,T.node.injEq] at he
      exact ne he.1.symm

theorem OptionalSlot.updates (q : OptionalSlot key) (h : Keyed x) (xs : List (String × T)) :
    slot (setSlots x xs) key =
      xs.foldl (fun old pair => if pair.1 = key then pair.2 else old) (slot x key) := by
  induction xs generalizing x with
  | nil => rfl
  | cons pair more ih =>
    change slot (setSlots (setSlot x pair.1 pair.2) more) key = _
    rw [ih (h.update _ _).1,q.update h]
    rfl

theorem keyed_batch (h : Keyed x) (xs : List (String × T)) : Keyed (setSlots x xs) := by
  induction xs generalizing x with
  | nil => exact h
  | cons pair more ih => exact ih (h.update pair.1 pair.2).1

theorem OptionalSlot.preserve (q : OptionalSlot key) (h : Keyed x)
    (change : Objects.Object → Objects.Object) :
    slot (Concrete.modify x change) key = slot x key := by
  obtain ⟨a,c,m,rfl,_⟩ := h
  change slot (record (change a) c m) key = _
  rw [q,q]

theorem formals_key : OptionalSlot "object_formal_parameters_" := by intro o c m; rfl
theorem scope_key : OptionalSlot "object_scope_" := by intro o c m; rfl
theorem code_key : OptionalSlot "object_code_" := by intro o c m; rfl
theorem call_key : OptionalSlot "object_call_" := by intro o c m; rfl

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.OptionalSlot.update
#print axioms JsProof.JSCert.Source.Binding.OptionalSlot.updates
#print axioms JsProof.JSCert.Source.Binding.keyed_batch
#print axioms JsProof.JSCert.Source.Binding.OptionalSlot.preserve
#print axioms JsProof.JSCert.Source.Binding.formals_key
#print axioms JsProof.JSCert.Source.Binding.scope_key
#print axioms JsProof.JSCert.Source.Binding.code_key
#print axioms JsProof.JSCert.Source.Binding.call_key
