import JSiteProtoCycle

/-!
A supplied intermediate instruction is not an ECMAScript program.
The public source execution of Object.create must first allocate a
fresh object. The witness below starts at its second continuation.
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

structure Collision (cfg : Input) (s : State) (ctx : Typed.Context)
    (r : HeapReplay.Ready s l o c m) : Prop where
  before : StateOK s.val
  after : ¬ StateOK (update r (F.value_object_1 l)).val
  checkedBefore : checkTables s.val = true
  checkedAfter : checkTables (update r (F.value_object_1 l)).val = true
  execution : PropertyRead.Exposed cfg (stage s ctx r (F.value_object_1 l))

theorem collision (r : HeapReplay.Ready s l o c m) (table : NoSymbols.Tables cfg)
    (state : StateOK s.val) (tables : ES5Tables s.val) (context : Context s.val ctx.val)
    (addr : l.val = loc i) : Collision cfg s ctx r := by
  have val : (F.value_object_1 l).val = edge (some i) := emitted addr
  have receiver : Value s.val (F.value_object_1 l).val := (emitted addr).symm ▸ live r state addr
  have input := entered_stage r state context state (.refl _) addr receiver
  have runStep := run s ctx r (F.value_object_1 l) cfg
  have failed := self_cycle r addr
  exact ⟨state,failed,state.checkTables_iff.mpr tables,payloads r state tables val,
    input,runStep,(NoSymbols.execution_iff table (NoSymbols.ofInput input)).mp runStep,
    fun valid => failed ((final_iff r val addr s ctx).mp valid)⟩

theorem global_collision (table : NoSymbols.Tables cfg) :
    ∃ o c m, ∃ r : HeapReplay.Ready PropertyRead.base PropertyRead.global o c m,
      Collision cfg PropertyRead.base PropertyRead.cx r := by
  obtain ⟨_,_,_,r,_⟩ := PropertyRead.global_ready
  have ok : Context PropertyRead.base.val PropertyRead.cx.val :=
    initial_typed_context (v:=false) (compute_eq (k:="false") (xs:=[]) r286 rfl rfl)
  exact ⟨_,_,_,r,collision r table initial_typed_state initial_tables ok (i:=21) rfl⟩

theorem default_collision :
    ∃ o c m, ∃ r : HeapReplay.Ready PropertyRead.base PropertyRead.global o c m,
      Collision {} PropertyRead.base PropertyRead.cx r :=
  global_collision NoSymbols.defaultTables

end JsProof.JSCert.Typed.Invariant.Prototype
