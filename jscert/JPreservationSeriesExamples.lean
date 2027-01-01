import JPreservationSeriesLiteral

/-!
Three script layouts with independent literal values and loop options.
Moving the throw across the loop changes whether the loop must run.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {l v k w : T} {strict : Bool}

def valueFile (strict guard jump : Bool) (value : Literal l v) :=
  (((Alignment.nil strict).eval value).loop guard jump).script

def earlyFile (strict guard jump : Bool) (value : Literal l v) (error : Literal k w) :=
  ((((Alignment.nil strict).eval value).raise error).loop guard jump).script

def lateFile (strict guard jump : Bool) (value : Literal l v) (error : Literal k w) :=
  ((((Alignment.nil strict).eval value).loop guard jump).raise error).script

theorem start_value (bridge : Projects (Execution.Derives cfg)) (strict : Bool)
    (value : Literal l v) :
    Plan cfg F.state_initial_0 (entry strict) [evaluate l] F.state_initial_0.val (result "normal" v) :=
  .first (literal_normal (st := F.state_initial_0) (cx := entry strict)
    bridge value initial_typed_state (entry_context strict))

theorem start_throw (bridge : Projects (Execution.Derives cfg)) (strict : Bool)
    (error : Literal k w) :
    Effect cfg F.state_initial_0.val (entry strict).val (raise k)
      F.state_initial_0.val (result "throw" w) :=
  literal_throw (st := F.state_initial_0) (cx := entry strict)
    bridge error initial_typed_state (entry_context strict)

theorem keep_plan (bridge : Projects (Execution.Derives cfg)) (strict jump : Bool)
    (value : Literal l v) :
    Plan cfg F.state_initial_0 (entry strict) [evaluate l,afterLoop false jump]
      F.state_initial_0.val (result "normal" v) := by
  have idle := Loop.idle (st := F.state_initial_0) (cx := entry strict)
    bridge initial_typed_state (entry_context strict) (Global.block_source jump) (body_typed jump)
  exact (start_value bridge strict value).keeps (.inr (.primitive value.value)) idle

theorem stalled_plan (bridge : Projects (Execution.Derives cfg)) (strict jump : Bool)
    (value : Literal l v) :
    Stalled cfg F.state_initial_0 (entry strict) [evaluate l,afterLoop true jump] := by
  obtain ⟨source,typed,never⟩ := Loop.repeating (st := F.state_initial_0)
    (cx := entry strict) bridge initial_typed_state (entry_context strict) jump
  exact (start_value bridge strict value).stalls (.inr (.primitive value.value)) source typed never

theorem throw_plan (bridge : Projects (Execution.Derives cfg)) (strict guard jump : Bool)
    (value : Literal l v) (error : Literal k w) :
    Plan cfg F.state_initial_0 (entry strict) [evaluate l,raise k,afterLoop guard jump]
      F.state_initial_0.val (result "throw" w) := by
  have exits := (start_value bridge strict value).throwing (.inr (.primitive value.value))
    (start_throw bridge strict error)
  have abrupt : Abrupt (result "throw" w) :=
    by exact (by decide : ("restype_throw" : String) ≠ "restype_normal")
  have ok : SyntaxOK [afterLoop guard jump] := by
    intro y mem
    rw [List.mem_singleton.mp mem]
    exact ⟨(after guard jump).source,(after guard jump).typed⟩
  exact exits.skip abrupt ok

theorem value_iff (bridge : Projects (Execution.Derives cfg)) (strict guard jump : Bool)
    (value : Literal l v) (out : Out) :
    Execution.Derives cfg (.javascript (valueFile strict guard jump value) out) ↔
      guard = false ∧ out.val = normalOut F.state_initial_0.val v := by
  have prepared := (((Alignment.nil strict).eval value).loop guard jump).ready
  cases guard with
  | false =>
    exact ⟨fun run => ⟨rfl,((keep_plan bridge strict jump value).script_iff prepared).mp run⟩,
      fun eq => ((keep_plan bridge strict jump value).script_iff prepared).mpr eq.2⟩
  | true =>
    exact ⟨fun run => False.elim ((stalled_plan bridge strict jump value).excludes_script prepared run),
      fun eq => by cases eq.1⟩

theorem early_iff (bridge : Projects (Execution.Derives cfg)) (strict guard jump : Bool)
    (value : Literal l v) (error : Literal k w) (out : Out) :
    Execution.Derives cfg (.javascript (earlyFile strict guard jump value error) out) ↔
      out.val = done F.state_initial_0.val (result "throw" w) :=
  (throw_plan bridge strict guard jump value error).script_iff
    ((((Alignment.nil strict).eval value).raise error).loop guard jump).ready

theorem late_iff (bridge : Projects (Execution.Derives cfg)) (strict guard jump : Bool)
    (value : Literal l v) (error : Literal k w) (out : Out) :
    Execution.Derives cfg (.javascript (lateFile strict guard jump value error) out) ↔
      guard = false ∧ out.val = done F.state_initial_0.val (result "throw" w) := by
  have prepared := ((((Alignment.nil strict).eval value).loop guard jump).raise error).ready
  cases guard with
  | false =>
    have exits := (keep_plan bridge strict jump value).throwing (.inr (.primitive value.value))
      (start_throw bridge strict error)
    exact ⟨fun run => ⟨rfl,(exits.script_iff prepared).mp run⟩,
      fun eq => (exits.script_iff prepared).mpr eq.2⟩
  | true =>
    have blocked := (stalled_plan bridge strict jump value).push
      (raise_source error) (raise_typed error)
    exact ⟨fun run => False.elim (blocked.excludes_script prepared run),fun eq => by cases eq.1⟩

end JsProof.JSCert.Typed.Invariant.Script.Series
