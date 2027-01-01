import JPreservationSeriesHandled

/-!
ES5 script examples with any number of effectful statements. Inserting
the same throw immediately before or immediately after this interval
does not change the thrown value, but changes the resulting state.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Total.Heap Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {strict : Bool} {l v k w : T} {out : Out}

def handledFile (strict : Bool) (first : Literal l v) (bs : List Handler) :=
  (((Alignment.nil strict).eval first).sequence bs).script

def raisingFile (strict late : Bool) (first : Literal l v) (error : Literal k w)
    (bs : List Handler) :=
  if late then ((((Alignment.nil strict).eval first).sequence bs).raise error).script
  else ((((Alignment.nil strict).eval first).raise error).sequence bs).script

def afterHandlers (bs : List Handler) := install F.state_initial_0.val 1 bs

theorem at_start : Allocation F.state_initial_0.val 1 := state_projection.symm ▸ allocation_start

theorem handler_plan (bridge : Projects (Execution.Derives cfg)) (strict : Bool)
    (first : Literal l v) (bs : List Handler) :
    Plan cfg F.state_initial_0 (entry strict) ([evaluate l] ++ bodies bs)
      (afterHandlers bs) (result "normal" v) :=
  (start_value bridge strict first).handled (mid := F.state_initial_0) bridge
    (.inr (.primitive first.value)) at_start bs

theorem handler_exit_plan (bridge : Projects (Execution.Derives cfg)) (strict late : Bool)
    (first : Literal l v) (error : Literal k w) (bs : List Handler) :
    ∃ xs, Ready (raisingFile strict late first error bs) strict xs ∧
      Plan cfg F.state_initial_0 (entry strict) xs
        (if late then afterHandlers bs else F.state_initial_0.val) (result "throw" w) := by
  have saved : Saved F.state_initial_0.val v := .inr (.primitive first.value)
  cases late with
  | false =>
    have front := (start_value bridge strict first).throwing saved (start_throw bridge strict error)
    have abrupt : Abrupt (result "throw" w) :=
      by exact (by decide : ("restype_throw" : String) ≠ "restype_normal")
    exact ⟨_,((((Alignment.nil strict).eval first).raise error).sequence bs).ready,
      front.skip_handlers abrupt bs⟩
  | true =>
    have front := handler_plan bridge strict first bs
    have ready := front.asBlock.effect
    let mid : St := ⟨_,ready.typed⟩
    have last := literal_throw (st := mid) (cx := entry strict) bridge error
      ready.final (ready.context.later ready.frame)
    exact ⟨_,((((Alignment.nil strict).eval first).sequence bs).raise error).ready,
      front.throwing (saved.later ready.frame) last⟩

theorem handler_exit (bridge : Projects (Execution.Derives cfg)) (strict late : Bool)
    (first : Literal l v) (error : Literal k w) (bs : List Handler) (o : Out) :
    Execution.Derives cfg (.javascript (raisingFile strict late first error bs) o) ↔
      o.val = done (if late then afterHandlers bs else F.state_initial_0.val) (result "throw" w) := by
  obtain ⟨_,ready,plan⟩ := handler_exit_plan bridge strict late first error bs
  exact plan.script_iff ready

theorem handler_stores (bridge : Projects (Execution.Derives cfg)) (strict : Bool)
    (first : Literal l v) (bs : List Handler) :
    let file := handledFile strict first bs
    ∃ o, Execution.Derives cfg (.javascript file o) ∧
      Certified (.javascript file o) F.state_initial_0.val (entry strict).val
        (afterHandlers bs) (result "normal" v) ∧
      Recorded F.state_initial_0.val 1 bs (o.val.atN 0) ∧
      (∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o) := by
  have h := handler_plan bridge strict first bs
  have checked := (((Alignment.nil strict).eval first).sequence bs).ready
  obtain ⟨o,d,cert,unique⟩ := h.script_unique checked
  refine ⟨o,d,cert,?_,unique⟩
  rw [(h.script_iff checked).mp d]
  exact install_exact at_start bs

end JsProof.JSCert.Typed.Invariant.Script.Series
