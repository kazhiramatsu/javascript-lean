import JSiteDataAccessAll

/-!
JsPrettyRules.v 3444–3457. Isolate the two equality premises in the
second Object.create continuation and its final undefined branch.
Freshness must come from the preceding allocation, not object_binds.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}

def edge (parent : Option Nat) := (parent.map loc).getD nullV

def revised (o : Objects.Object) (parent : Option Nat) : Objects.Object :=
  {o with prototype := parent}

def loaded (r : HeapReplay.Ready s l o c m) : E .t_object := ⟨_,r.typed⟩

def update (r : HeapReplay.Ready s l o c m) (p : E .t_value) :=
  F.object_write_3 s l (F.object_set_proto_2 (loaded r) p)

theorem binds (r : HeapReplay.Ready s l o c m) : holds (F.object_binds_3 s l (loaded r)) := by
  change op {} "object_binds" [s.val,l.val,record o c m] = yes
  rw [compute_eq (v:=flag (getObj s.val l.val == record o c m)) r324
    (by simp [r.state,r.pointer,r.valid]) rfl,r.found,(T.beq_iff _ _).mpr rfl]
  rfl

theorem defined (parent : Option Nat) : (edge parent).ok = true := by
  cases parent <;> simp [edge,loc,nullV,T.ok]

theorem change_record (r : HeapReplay.Ready s l o c m) (val : p.val = edge parent) :
    (F.object_set_proto_2 (loaded r) p).val = record (revised o parent) c m := by
  change op {} "object_set_proto" [record o c m,p.val] = _
  rw [val]
  exact compute_eq r365 (both_ok r.valid (defined parent)) (by cases parent <;> rfl)

theorem write (r : HeapReplay.Ready s l o c m) (val : p.val = edge parent) :
    (update r p).val = store s.val l.val (record (revised o parent) c m) := by
  change op {} "object_write" [s.val,l.val,(F.object_set_proto_2 (loaded r) p).val] = _
  rw [change_record r val]
  exact compute_eq r373 (by simp [r.state,r.pointer,r.ok]) rfl

theorem ready (r : HeapReplay.Ready s l o c m) (val : p.val = edge parent) :
    HeapReplay.Ready (update r p) l (revised o parent) c m :=
  r.next (write r val)

def stage (before : State) (ctx : Typed.Context) (r : HeapReplay.Ready s l o c m)
    (p : E .t_value) := Judgment.expr before ctx
  (F.spec_call_object_create_2_3 (F.out_ter_2 s l) p F.undef_0)
  (F.out_ter_2 (update r p) l)

theorem run (before : State) (ctx : Typed.Context) (r : HeapReplay.Ready s l o c m)
    (p : E .t_value) (cfg : Input) : Execution.Derives cfg (stage before ctx r p) :=
  .red_spec_call_object_object_create_2 s before ctx l (loaded r) _ _ p F.undef_0 _ (binds r) rfl rfl
    (.red_spec_call_object_object_create_3_undef (update r p) ctx l)

end JsProof.JSCert.Typed.Invariant.Prototype
