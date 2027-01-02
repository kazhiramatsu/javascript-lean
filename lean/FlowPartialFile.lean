import FlowPartialMachine
import FlowRefutation

/-!
All-input partial correctness for every declaration, including unexported
helpers. Total verification is equivalent to this certificate together
with termination on the declared domains. Every admissible counterexample
to a precondition or postcondition also refutes this certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Partial
open Conditions

structure Checked (m : Module) (cs : Contracts) : Prop where
  nonempty : m ≠ []
  names : cs.map Contract.name = m.map Decl.name
  distinct : (cs.map Contract.name).Nodup
  all : ∀ id fn, Module.functionAt m id = some fn →
    ∃ c, contractAt cs id = some c ∧ c.name = fn.name ∧ c.live m ∧
      ∀ s r args, c.pre s.heap r args →
        Valid (guarded m cs) (entryCall id r args) (c.ensures s r args) s

def Terminates (m : Module) (cs : Contracts) :=
  ∀ id fn c, Module.functionAt m id = some fn → contractAt cs id = some c →
    ∀ s r args, c.pre s.heap r args →
      ∃ out t, Runs (system m) (entryCall id r args) s out t

structure ModuleResult (source : String) (m : Module) (cs : Contracts) : Prop where
  binding : parse source = .ok m
  checked : Checked m cs

structure GraphResult (files : List Graph.File) (img : Graph.Image) (cs : Contracts) : Prop where
  binding : Graph.link files = .ok img
  linked : Graph.Linked files img
  checked : Checked img.code cs

variable {m : Module} {cs : Contracts} {fn : Decl} {c : Contract}
  {id : Nat} {s : World} {r : Val} {args : List Val} {source : String}
  {files : List Graph.File} {img : Graph.Image} {why : Issue}

theorem Checked.result (ok : Checked m cs) (parsed : parse source = .ok m) :
    ModuleResult source m cs := ⟨parsed,ok⟩

theorem Checked.graph (ok : Checked img.code cs) (linked : Graph.link files = .ok img) :
    GraphResult files img cs := ⟨linked,Graph.link_exact.mp linked,ok⟩

theorem Checked.invoke (ok : Checked m cs) (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c) (pre : c.pre s.heap r args) :
    Valid (guarded m cs) (entryCall id r args) (c.ensures s r args) s := by
  obtain ⟨d,hit,_,_,proof⟩ := ok.all id fn found
  cases Option.some.inj (hit.symm.trans listed)
  exact proof s r args pre

theorem Checked.execution (ok : Checked m cs) (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c) (pre : c.pre s.heap r args) :
    SafePath (guarded m cs) (c.ensures s r args) (VM.start (entryCall id r args) s) :=
  safePath_iff.mpr (ok.invoke found listed pre)

theorem verified_iff : Verified m cs ↔ Checked m cs ∧ Terminates m cs := by
  constructor
  · intro ok
    refine ⟨⟨ok.nonempty,ok.coverage.1,ok.coverage.2,?_⟩,?_⟩
    · intro i d found
      obtain ⟨contract,hit,sat⟩ := ok.lookup found
      exact ⟨_,hit,sat.named,sat.live,fun _ _ _ pre =>
        (total_iff.mp (ok.invocation found hit pre)).1⟩
    · intro i d contract found hit s recv xs pre
      exact (total_iff.mp (ok.invocation found hit pre)).2
  · rintro ⟨ok,term⟩
    refine ⟨ok.nonempty,ok.names ▸ ok.distinct,Checks.of_entries ok.names ?_⟩
    intro i d contract found listed
    obtain ⟨actual,hit,named,live,proof⟩ := ok.all (i+1) d found
    cases Option.some.inj (hit.symm.trans listed)
    refine ⟨named,live,?_⟩
    intro heap recv xs pre
    let initial : World := ⟨heap,[],.undef⟩
    have full := total_iff.mpr ⟨proof initial recv xs pre,
      term (i+1) d _ found hit initial recv xs pre⟩
    have body := (wp.send_iff.mp full).2
    change wp _ (Flow.expand m (.invoke (i+1) recv xs)) _ initial at body
    have resolve : Module.functionAt m (i+1) = some d := found
    rw [Flow.expand,resolve] at body
    exact (wp.enter.mp body).consequence (fun _ _ yes => yes.1)

theorem module_iff :
    Flow.ModuleResult source m cs ↔ ModuleResult source m cs ∧ Terminates m cs := by
  rw [Flow.ModuleResult.iff,verified_iff]
  exact ⟨fun ⟨binding,ok,term⟩ => ⟨⟨binding,ok⟩,term⟩,
    fun ⟨ok,term⟩ => ⟨ok.binding,ok.checked,term⟩⟩

theorem graph_iff :
    Flow.GraphResult files img cs ↔ GraphResult files img cs ∧ Terminates img.code cs := by
  constructor
  · intro g
    refine ⟨⟨g.binding,g.linked,g.nonempty,g.names,g.distinct,?_⟩,?_⟩
    · intro i d found
      obtain ⟨contract,hit,name,live,proof⟩ := g.all i d found
      exact ⟨_,hit,name,live,fun _ _ _ pre =>
        (total_iff.mp (proof _ _ _ pre).guarded_wp).1⟩
    · intro i d contract found listed s recv xs pre
      obtain ⟨actual,hit,_,_,proof⟩ := g.all i d found
      cases Option.some.inj (hit.symm.trans listed)
      exact (total_iff.mp (proof _ _ _ pre).guarded_wp).2
  · rintro ⟨ok,term⟩
    exact (verified_iff.mpr ⟨ok.checked,term⟩).graph ok.binding

theorem Checked.counterexample (ok : Checked m cs) (bad : Counterexample m cs id why) :
    why = .divergence := by
  obtain ⟨fn,c,h,r,args,found,_,listed,_,_,pre,witness⟩ := bad.witness
  have safe := ok.invoke (s := ⟨h,[],.undef⟩) found listed pre
  cases why with
  | precondition =>
    obtain ⟨_,_,site,no⟩ := witness
    exact False.elim (no (safe.policy _ _ site))
  | postcondition =>
    obtain ⟨_,_,ran,no⟩ := witness
    exact False.elim (no (safe.result _ _ ran).1)
  | divergence => rfl

end JsProof.Flow.Partial
