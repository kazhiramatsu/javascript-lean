import FlowInspect
import FlowConditionFile
import FlowGraph

/-!
A counterexample starts from an admissible call to a declared export.
The entry condition holds. All contracts have witnesses, and the list
matches the declarations. Missing coverage and unsupported instructions
are proof gaps and cannot certify a false contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

inductive Issue where
  | precondition
  | postcondition
  | divergence

def entryCall (id : Nat) (r : Val) (args : List Val) : Action Val :=
  .send (.invoke id r args)

/-- The uninstrumented operational semantics determines which calls
are reached, what the answer is, and whether a program runs forever. -/
def violation (m : Module) (cs : Contracts) (id : Nat) (s : World)
    (r : Val) (args : List Val) (c : Contract) : Issue → Prop
  | .precondition => ∃ q t, Visits (Flow.expand m) (entryCall id r args) s q t ∧ ¬ permit m cs q t
  | .postcondition => ∃ out t, Runs (system m) (entryCall id r args) s out t ∧
      ¬ c.post s.heap r args out t.heap
  | .divergence => VM.Spins (Flow.expand m) (VM.start (entryCall id r args) s)

structure Counterexample (m : Module) (cs : Contracts) (id : Nat) (why : Issue) : Prop where
  coverage : cs.map Contract.name = m.map Decl.name
  distinct : (m.map Decl.name).Nodup
  live : ∀ c ∈ cs, c.live m
  witness : ∃ fn c h r args, Module.functionAt m id = some fn ∧
    fn.exported = true ∧ contractAt cs id = some c ∧ c.name = fn.name ∧
    admissible m h r args ∧ c.pre h r args ∧ violation m cs id ⟨h,[],.undef⟩ r args c why

variable {m : Module} {cs : Contracts} {id : Nat} {why : Issue}
  {s : World} {r : Val} {args : List Val} {c : Contract} {source : String}
  {files : List Graph.File} {img : Graph.Image}

theorem denied {q : Request} {u : World}
    (fault : Fails (guarded m cs) (entryCall id r args) s (.denied q u)) :
    violation m cs id s r args c .precondition :=
  ⟨q,u,fault.reached⟩

theorem violation.refute (bad : violation m cs id s r args c why) : ¬ CorrectCall m cs id s r args c := by
  intro correct
  cases why with
  | precondition =>
    obtain ⟨_,_,site,no⟩ := bad
    obtain ⟨_,_,ran,_⟩ := correct.guarded_wp
    exact no (ran.authorized _ _ site)
  | postcondition =>
    obtain ⟨_,_,ran,no⟩ := bad
    exact no (correct.allRuns _ _ ran).1
  | divergence => exact diverges (m := guarded m cs) (p := entryCall id r args) bad correct.guarded_wp

theorem Counterexample.reject (bad : Counterexample m cs id why) :
    ¬(∀ i fn, Module.functionAt m i = some fn →
      ∃ contract, contractAt cs i = some contract ∧ contract.name = fn.name ∧ contract.live m ∧
        ∀ w recv xs, contract.pre w.heap recv xs → CorrectCall m cs i w recv xs contract) := by
  intro all
  obtain ⟨fn,c,h,r,args,found,_,listed,_,_,pre,witness⟩ := bad.witness
  obtain ⟨other,hit,_,_,correct⟩ := all id fn found
  cases Option.some.inj (hit.symm.trans listed)
  exact witness.refute (correct ⟨h,[],.undef⟩ r args pre)

theorem Counterexample.not_verified (bad : Counterexample m cs id why) : ¬ Verified m cs := by
  intro checked
  apply bad.reject
  intro i fn found
  obtain ⟨d,hit,sat⟩ := checked.lookup found
  exact ⟨d,hit,sat.named,sat.live,fun _ _ _ pre => checked.correct found hit pre⟩

structure Refutation (source : String) (m : Module) (cs : Contracts) (id : Nat) (why : Issue) : Prop where
  binding : parse source = .ok m
  evidence : Counterexample m cs id why
  rejected : ¬ModuleResult source m cs

theorem Counterexample.for_source (bad : Counterexample m cs id why) (parsed : parse source = .ok m) :
    Refutation source m cs id why := ⟨parsed,bad,fun ok => bad.reject ok.all⟩

structure GraphRefutation (files : List Graph.File) (img : Graph.Image) (cs : Contracts)
    (id : Nat) (why : Issue) : Prop where
  binding : Graph.link files = .ok img
  evidence : Counterexample img.code cs id why
  rejected : ¬GraphResult files img cs

theorem Counterexample.graph (bad : Counterexample img.code cs id why)
    (linked : Graph.link files = .ok img) : GraphRefutation files img cs id why :=
  ⟨linked,bad,fun ok => bad.reject ok.all⟩

end JsProof.Flow.Conditions
