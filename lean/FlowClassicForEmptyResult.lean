import FlowClassicForEmptyLoop
import Test262ClassicForEmpty

/-!
Both editions have identical stores but give distinct completions for
a positive count. The 2025 profile retains the bound and SameValue test
separately from the exact cost and final binding state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForEmptyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Simulation)
open ClassicForEmpty (Site Store Rules selected last projection location caller)
open ForOf (Exit Scalar Fault)
variable {site : Site} {s t : Store} {v : Scalar} {strict : Bool}
  {p : ClassicForEmpty.Program} {kind : ClassicForEmpty.Context}


def Result (site : Site) (rules : Rules) (limit : Nat) : ClassicFor.Final Store :=
  ⟨.body,.stop none (some (ClassicForEmpty.returned rules limit)),site.holding (.num limit)⟩

theorem change_of_rules (site : Site) (strict : Bool) (n : Nat) :
    Execution (concrete strict .es5 (n+1)) [] (n+2) (site.holding .undef)
      (Result site .es5 (n+1)) ∧
    Execution (concrete strict .edition16 (n+1)) [] (n+2) (site.holding .undef)
      (Result site .edition16 (n+1)) ∧
    (Result site .es5 (n+1)).exit.finish = .normal (some (.num n)) ∧
    (Result site .edition16 (n+1)).exit.finish = .normal (some .undef) ∧
    (Result site .es5 (n+1)).state = (Result site .edition16 (n+1)).state :=
  ⟨executed ..,executed ..,rfl,rfl,rfl⟩

structure Observed (kind : ClassicForEmpty.Context) (strict : Bool)
    (p : ClassicForEmpty.Program) : Prop where
  bound : p.limit ≤ 1000
  trace : Execution (concrete strict .edition16 p.limit) [] (p.limit+1)
    ((location kind strict p).holding .undef) (Result (location kind strict p) .edition16 p.limit)
  view : CounterView kind strict p
  final : (Result (location kind strict p) .edition16 p.limit).exit.finish = .normal (some .undef)
  matched : Harness.same .undef p.expected.datum = true

theorem observed_iff : Observed kind strict p ↔ ClassicForEmpty.Observed kind strict p := by
  have bridge (initial : Nat) :=
    carried (site := location kind strict p) (strict := strict) (rules := .edition16)
      (limit := p.limit) (n := p.limit+1) (r := last .edition16 p.limit) (initial := initial)
  exact ⟨fun ok => ⟨ok.bound,fun i => (bridge i).mp ok.trace,view_iff.mp ok.view,ok.final,ok.matched⟩,
    fun ok => ⟨ok.bound,(bridge 0).mpr (ok.trace 0),view_iff.mpr ok.view,ok.final,ok.matched⟩⟩

theorem visible (ok : Observed kind strict p) :
    let site := location kind strict p
    ∃ out : ClassicFor.Final Store, Execution (concrete strict .edition16 p.limit) [] (p.limit+1)
      (site.holding .undef) out ∧ out.exit.finish = .normal (some .undef) ∧
      Trace load out.state (.num p.limit) out.state ∧
      out.state.global = caller kind strict p.declares (.num p.limit) :=
  ⟨_,ok.trace,ok.final,ok.view.2.2⟩

end JsProof.Test262.ClassicForEmptyComposition
