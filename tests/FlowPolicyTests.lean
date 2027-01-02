import FlowSpecs
import Test262Reflexivity

/-!
Two bad calls followed by an infinite loop. A policy that permits zero
exposes the second call. Restoring the first gate rejects the earlier
one even if the report starts with evidence about the second.
-/
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PolicyTests
open Conditions

def source := "function use(x){return x} export function go(){use(0n);use(1n);while(true){}}"

def code : Module :=
  [⟨"use",["x"],false,[.ret (.ident "x")]⟩,
   ⟨"go",[],true,[.expr (.call (.ident "use") [.lit (big 0)]),
     .expr (.call (.ident "use") [.lit (big 1)]),.loop (.lit (flag true)) (.block [])]⟩]

theorem parsed : parse source = .ok code := by kernel_rfl

def gates (zero : Bool) := [
  Gate.ofBool "use" (fun _ _ xs => match xs with
    | [.primitive (.big x)] => if x = 0 then zero else decide (x ≠ 1)
    | _ => false) (fun _ _ _ _ _ => True),
  Gate.ofBool "go" (fun _ _ _ => true) (fun _ _ _ _ _ => True)]

abbrev request := entryCall 2 .undef []
abbrev start := Module.initial code
def caller : World := ⟨start.heap,[Env.params [] []],.undef⟩
def observed (zero : Bool) (depth : Nat) :=
  inspect (JsProof.Flow.expand code) (Gate.allow code (gates zero)) depth request start

theorem pending : observed false 1 = .pending (.invoke 1 .undef [big 0]) caller := by rfl
theorem first : observed false 2 = .failed (.denied (.invoke 1 .undef [big 0]) caller) := by rfl
theorem second : observed true 2 = .failed (.denied (.invoke 1 .undef [big 1]) caller) := by rfl

theorem later : Visits (JsProof.Flow.expand code) request start (.invoke 1 .undef [big 1]) caller := by
  have failed : Fails (guarded code ((gates true).map Gate.spec)) request start
      (.denied (.invoke 1 .undef [big 1]) caller) :=
    inspected_as (Gate.agrees code (gates true)) (n := 2) second
  exact failed.reached.1

theorem earlier : Policy.Denied (guarded code ((gates false).map Gate.spec)) request start :=
  Policy.visit_denied (Gate.agrees code (gates false)) later
    (fun ok => Bool.false_ne_true ((Gate.agrees code (gates false) _ _).mpr ok))

theorem selected {q : Request} {s : World} {d : Nat}
    (found : observed false d = .failed (.denied q s)) :
    q = .invoke 1 .undef [big 0] ∧ s = caller :=
  Policy.unique (Gate.agrees code (gates false)) (p := request) (s := start)
    (i := d) (j := 2) found first

theorem diverges : VM.Spins (JsProof.Flow.expand code) (VM.start request start) := by
  apply VM.Spins.before (VM.pending_loop code _ _ _)
  repeat' first | exact .refl | refine .next rfl ?_

end JsProof.Flow.PolicyTests

#print axioms JsProof.Flow.PolicyTests.parsed
#print axioms JsProof.Flow.PolicyTests.pending
#print axioms JsProof.Flow.PolicyTests.first
#print axioms JsProof.Flow.PolicyTests.second
#print axioms JsProof.Flow.PolicyTests.later
#print axioms JsProof.Flow.PolicyTests.earlier
#print axioms JsProof.Flow.PolicyTests.selected
#print axioms JsProof.Flow.PolicyTests.diverges
