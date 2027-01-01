import JPreservationSeriesCaught
import JPreservationEquivalence

/-! The whole-script judgments include declaration instantiation.
    These are JSCert ES5 completion values. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Total.Heap Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {l v k w : T}

theorem catches (cfg : Input) (strict : Bool) (first : Literal l v) (bs : List Handler)
    (o : Out) : Execution.Derives cfg (.javascript (handledFile strict first bs) o) ↔
      o.val = normalOut (afterHandlers bs) v :=
  (handler_plan (execution_projects cfg) strict first bs).script_iff
    (((Alignment.nil strict).eval first).sequence bs).ready

theorem catches_certified (cfg : Input) (strict : Bool) (first : Literal l v) (bs : List Handler) :
    let file := handledFile strict first bs
    ∃ o, Execution.Derives cfg (.javascript file o) ∧
      Certified (.javascript file o) F.state_initial_0.val (entry strict).val
        (afterHandlers bs) (result "normal" v) ∧
      Recorded F.state_initial_0.val 1 bs (o.val.atN 0) ∧
      (∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o) :=
  handler_stores (execution_projects cfg) strict first bs

theorem catches_exit (cfg : Input) (strict late : Bool)
    (first : Literal l v) (error : Literal k w) (bs : List Handler) (o : Out) :
    Execution.Derives cfg (.javascript (raisingFile strict late first error bs) o) ↔
      o.val = done (if late then afterHandlers bs else F.state_initial_0.val) (result "throw" w) :=
  handler_exit (execution_projects cfg) strict late first error bs o

theorem catches_order (cfg : Input) (strict : Bool)
    (first : Literal l v) (error : Literal k w) (bs : List Handler) (ne : bs ≠ []) :
    let file := fun late => raisingFile strict late first error bs
    ∃ a b, Execution.Derives cfg (.javascript (file false) a) ∧
      Execution.Derives cfg (.javascript (file true) b) ∧
      a.val.atN 1 = result "throw" w ∧ b.val.atN 1 = result "throw" w ∧
      a.val.atN 0 = F.state_initial_0.val ∧
      Recorded F.state_initial_0.val 1 bs (b.val.atN 0) ∧ a.val.atN 0 ≠ b.val.atN 0 := by
  have bridge := execution_projects cfg
  obtain ⟨_,src1,early⟩ := handler_exit_plan bridge strict false first error bs
  obtain ⟨_,src2,late⟩ := handler_exit_plan bridge strict true first error bs
  obtain ⟨a,run,_,_⟩ := early.script_unique src1
  obtain ⟨b,proceed,_,_⟩ := late.script_unique src2
  refine ⟨a,b,run,proceed,?_⟩
  rw [(early.script_iff src1).mp run,(late.script_iff src2).mp proceed]
  have r := install_exact at_start bs
  exact ⟨rfl,rfl,rfl,r,(r.changed at_start ne).symm⟩

end JsProof.JSCert.Typed.Invariant.Script.Series
