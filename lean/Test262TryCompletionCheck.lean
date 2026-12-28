import Test262TryCompletionRead

/-!
Every outer assertion carries the complete scan witness, inner reader, protected execution, exact loop trace and SameValue. The earlier Script value, prior body value and handler result are irrelevant to the final transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCompletion
open GeneratorMeta (unpack repack)

def Probe.evaluate (p : Probe) : Option Bool := do
  let ts ← WhileEval.decode p.input
  let code ← inner ts
  let (.normal (some (.primitive answer)),_) ← code.run | none
  pure (Harness.same answer p.want)

def Probe.Checked (p : Probe) :=
  ∃ ts code, WhileEval.decode p.input = some ts ∧ inner ts = some code ∧
    code.run = some (.normal (some (.primitive p.want)),code.finalState)

theorem evaluate_iff {p : Probe} : p.evaluate = some true ↔ p.Checked := by
  constructor
  · intro ok
    obtain ⟨ts,scan,ok⟩ := unpack ok
    obtain ⟨code,read,ok⟩ := unpack ok
    obtain ⟨_,answer,ok⟩ := unpack ok
    rw [result] at answer
    cases answer
    have hit : Harness.same code.answer p.want = true := Option.some.inj ok
    refine ⟨ts,code,scan,read,?_⟩
    rw [result,Script.out,(Harness.same_iff _ _).mp hit]
  · rintro ⟨ts,code,scan,read,ran⟩
    exact repack scan (repack read (repack ran (congrArg some ((Harness.same_iff _ _).mpr rfl))))

theorem Probe.Checked.exact {p : Probe} (ok : p.Checked) :
    ∃ ts code, (ScopeEval.Inner.code p.input).map Char.toNat = p.input ∧
      WhileEval.Scanned false (ScopeEval.Inner.code p.input) ts ∧ inner ts = some code ∧
      TryFlow.Execution .undef (attempt code.body) (some (handler code.rescue))
        (some code.cleanup) {} (code.exit,code.finalState) ∧
      TryLoop.Trace code.loop code.transfer.confirms false .undef {}
        (.normal (some (.primitive p.want)),⟨code.body.catches,false⟩) ∧
      code.carry.getD .undef = p.want := by
  obtain ⟨ts,code,yes,read,ran⟩ := ok
  have pair := Option.some.inj ((result code).symm.trans ran)
  have value : code.answer = p.want :=
    Objects.Value.primitive.inj (Option.some.inj
      (TryFlow.Result.normal.inj (congrArg Prod.fst pair)))
  obtain ⟨chars,scan⟩ := decoded yes
  refine ⟨_,_,chars,scan,read,protected_flow code,?_,value⟩
  rw [← value]
  exact count code

def check : Program → Bool
  | [] => true
  | p::ps => decide (p.evaluate = some true) && check ps

def Observed (p : Program) := ∀ q ∈ p, Probe.Checked q

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  induction p with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons p ps ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_iff,evaluate_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ q mem
      cases mem with
      | head => exact first
      | tail _ hit => exact rest q hit
    · intro ok
      exact ⟨ok _ (.head _),fun _ hit => ok _ (.tail _ hit)⟩

end JsProof.Test262.TryCompletion
