import JPreservationCatchWitness

/-!
Composition for a throwing body, a dynamically scoped catch and an
optional cleanup. The hypotheses specify computations of substatements.
They never assume a derivation of their enclosing try.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {cfg : Input} {s c k v body t p u q f w r : T} {n : Nat}

theorem recover_code (main : Source .t_stat body) (key : Name k)
    (handler : Source .t_stat p) (cleanup : Source (.opt .t_stat) f) :
    op {} "stat_try" [body,op {} "Some" [op {} "," [k,p]],f] = recover body k p f := by
  rw [arm_code key handler]
  exact node_eq r962 (three_ok main.clean (arm_source key handler).clean cleanup.clean)

theorem recover_exists (first : Effect cfg s c body t (result "throw" v))
    (h : Ready t c k v n) (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Has .t_stat (recover body k p f) ∧ ∃ o, Runs cfg s c (recover body k p f) o := by
  let start : St := ⟨s,first.origin.1⟩
  let cx : Ctx := ⟨c,first.origin.2⟩
  let after : St := ⟨t,first.typed⟩
  let saved : E .t_res := ⟨result "throw" v,first.result.typed first.final⟩
  let main : Stmt := ⟨body,first.statement⟩
  let branch : Stmt := ⟨p,handler.statement⟩
  have ready : Ready after.val cx.val k v n := h
  have eval : Execution.Derives cfg (.stat start cx main (F.out_ter_2 after saved)) := by
    apply Runs.typed
    change Runs cfg s c body (op {} "out_ter" [t,result "throw" v])
    rw [emit first.final first.result]
    exact first.witness
  obtain ⟨fin,o,ef,runCatch⟩ := thrown_exists start after ready saved rfl branch handler cleanup
  let armPart := F.Some_1 (F.sym42 (keyOf ready) branch)
  let statement := F.stat_try_3 main armPart fin
  have run := Execution.Derives.red_stat_try start cx main armPart fin o _ eval runCatch
  have code : statement.val = recover body k p f := by
    change op {} "stat_try" [body,op {} "Some" [op {} "," [k,p]],fin.val] = _
    rw [ef]
    exact recover_code first.source h.key handler.source cleanup.source
  exact ⟨code ▸ statement.property,o.val,Runs.adjust run rfl rfl code rfl⟩

theorem compose (bridge : Projects (Execution.Derives cfg))
    (first : Effect cfg s c body t (result "throw" v))
    (alloc : Allocation t n) (key : Name k) (hv : Value t v) (valid : Canonical v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Effect cfg s c (recover body k p f) w r := by
  have ready : Ready t c k v n :=
    ⟨first.final,first.context.later first.frame,alloc,key,hv⟩
  obtain ⟨stmt,out,run⟩ := recover_exists first ready handler cleanup
  obtain ⟨final,typed,last,result⟩ := cleanup.closed handler.final handler.typed handler.result
  have forced : Forces cfg s c (recover body k p f) (done w r) :=
    recover_forced bridge first ready valid handler cleanup
  have frame := (written_frame alloc k v).later first.final
  exact ⟨first.state,first.context,
    recover_source first.source key handler.source cleanup.source,stmt,
    final,typed,((first.frame.trans frame).trans handler.frame).trans last,
    result,(forced run) ▸ run,forced⟩

theorem catch_only (bridge : Projects (Execution.Derives cfg))
    (first : Effect cfg s c body t (result "throw" v))
    (alloc : Allocation t n) (key : Name k) (hv : Value t v) (valid : Canonical v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q) :
    Effect cfg s c (recover body k p absent) u q :=
  compose bridge first alloc key hv valid handler .skip

theorem catch_finally (bridge : Projects (Execution.Derives cfg))
    (first : Effect cfg s c body t (result "throw" v))
    (alloc : Allocation t n) (key : Name k) (hv : Value t v) (valid : Canonical v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Effect cfg u c f w r) :
    Effect cfg s c (recover body k p (present f)) w (carry q r) :=
  compose bridge first alloc key hv valid handler (.cleanup cleanup)

end JsProof.JSCert.Typed.Invariant.Catch
