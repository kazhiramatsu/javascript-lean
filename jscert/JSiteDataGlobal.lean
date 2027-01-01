import JSiteDataOwn

/-!
The post-state here is supplied by a host-side heap operation. The read
itself is a complete ordinary [[Get]], including actual method, property,
and descriptor lookup. There is no premise supplying the reply to [[Get]].
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 190000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

abbrev base := F.state_initial_0
abbrev cx := F.execution_ctx_initial_1 F.false_0
def global : E .t_object_loc := ⟨loc 21,.objectId 21⟩

theorem global_methods : Ordinary (getObj base.val global.val) := by
  rw [show base.val = initial from state_projection]
  change Ordinary (getObj initial (loc 21))
  have decideSlots :
      ((slot (getObj initial (loc 21)) "object_get_own_prop_" == atom "builtin_get_own_prop_default") &&
       (slot (getObj initial (loc 21)) "object_get_prop_" == atom "builtin_get_prop_default") &&
       (slot (getObj initial (loc 21)) "object_get_" == atom "builtin_get_default")) = true := by
    decide +kernel
  simp only [Bool.and_eq_true,T.beq_iff] at decideSlots
  exact ⟨decideSlots.1.1,decideSlots.1.2,decideSlots.2⟩

theorem global_ready : ∃ o c m, HeapReplay.Ready base global o c m ∧ Ordinary (record o c m) := by
  have state : StateOK base.val := initial_typed_state
  have live : IsObj (getObj base.val global.val) := state.builtin (i := 21) (by decide)
  have valid := live.clean
  obtain ⟨o,c,m,read,_,_⟩ := live
  have atHeap : 0 < base.val.args.length := by
    obtain ⟨_,alloc⟩ := state.allocation
    obtain ⟨_,_,layout⟩ := alloc.layout
    rw [layout]
    exact Nat.succ_pos _
  change getObj base.val global.val = record o c m at read
  exact ⟨o,c,m,⟨state.clean,atHeap,by simp [global,loc,T.ok],read,read ▸ valid⟩,
    read ▸ global_methods⟩

variable {name : Text} {v : Objects.Value}

def query (s : State) (good : Text.Valid name) (v : Objects.Value) :=
  Judgment.expr s cx (F.spec_object_get_2 global (HeapReplay.key good)) (DataGet.result s v true true true)

structure Hosted (cfg : Input) (s : State) (good : Text.Valid name) (v : Objects.Value) : Prop where
  edit : holds (F.object_set_property_5 base global (HeapReplay.key good) (HeapReplay.attribute (.fresh v)) s)
  observed : holds (F.object_property_4 s global (HeapReplay.key good) (HeapReplay.option (some (.fresh v))))
  state : StateOK s.val
  later : Later base.val s.val
  context : Context s.val cx.val
  input : InputOK (query s good v)
  both : DataGet.Both cfg (query s good v)
  checked : Inspection.Certified cfg (query s good v)
  exact : OutputOK (query s good v) ↔ Value s.val (.val v)

theorem hosted {cfg : Input} (table : NoSymbols.Tables cfg) (good : Text.Representable name)
    (live : LiveValue base.val v) : ∃ s, Hosted cfg s good.1 v := by
  obtain ⟨o,c,m,r,methods⟩ := global_ready
  let d : Objects.Descriptor := .fresh v
  let t := r.put good.1 d
  have safe := initial_typed_state.ready_put r good.1 (d:=d) live
  have hc : Context t.val cx.val := (initial_typed_context (v:=false) (compute_eq (k:="false") (xs:=[]) r286 rfl rfl)).later safe.2
  have after : HeapReplay.Ready t global (o.put (.string name) d) c m := r.afterPut good.1 d
  have well : InputOK (query t good.1 v) := ordinary_input (i:=21) safe.1 hc after rfl good _
  have seen : DataGet.Both cfg (query t good.1 v) :=
    current after (methods.put name d) good.1 (Objects.Object.own_put _ _ _) cfg cx
  exact ⟨t,⟨(r.set_iff good.1 d t).mpr rfl,r.put_read good.1 d,safe.1,safe.2,hc,well,seen,
    (NoSymbols.execution_iff table (NoSymbols.ofInput well)).mp seen.execution,
    ordinary_output safe.1 cx global _ v true true true⟩⟩

theorem hosted_big {cfg : Input} (table : NoSymbols.Tables cfg) (good : Text.Representable name)
    (z : Int) :
    ∃ s, Hosted cfg s good.1 (.primitive (.big z)) ∧ ¬ OutputOK (query s good.1 (.primitive (.big z))) := by
  obtain ⟨s,h⟩ := hosted (v:=.primitive (.big z)) table good (by trivial)
  refine ⟨s,h,fun out => ?_⟩
  cases h.exact.mp out with | primitive p => cases p

end JsProof.JSCert.Typed.Invariant.PropertyRead
