import JSourceMutableContract

/-! Total correctness and exact coverage for any candidate list of contracts. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {src : String} {cmds : List Param.Command} {cs : Contracts}

def Param.Meets (cmds : List Param.Command) (c : Contract) : Prop :=
  c.name = "run" ∧ c.live (Param.program cmds) ∧
    ∀ h r args, c.pre h r args → c.post h r args (.ok (Param.result cmds args)) h

theorem Param.verified {c : Contract} (ok : Param.Meets cmds c) :
    Verified (Param.program cmds) [c] := by
  refine ⟨List.cons_ne_nil _ _,?_,.cons ((Param.satisfies_iff _ _ cmds c).mpr ok) .nil⟩
  exact List.nodup_cons.mpr ⟨(by simp), .nil⟩

theorem Param.invocation (cmds : List Param.Command) (s : Flow.World) (r : Flow.Val)
    (args : List Flow.Val) :
    Flow.Runs (system (Param.program cmds)) (.send (.invoke 1 r args)) s
      (.ok (Param.result cmds args)) s := by
  have body := (Param.invoke_body (Param.program cmds) [] cmds s.heap r args).erase
  exact .request trivial (.read (.write (Flow.Runs.bind_iff.mpr
    ⟨_,_,body,.read (.write .done)⟩))) .done

theorem Param.required (ok : ModuleResult src (Param.program cmds) cs) :
    ∃ c, cs = [c] ∧ Param.Meets cmds c := by
  obtain ⟨c,found,named,live,all⟩ := ok.all 1 (Param.decl cmds) rfl
  have one : cs = [c] := by
    have names := ok.names
    cases cs with
    | nil => cases found
    | cons first rest =>
      have same : first = c := Option.some.inj found
      cases rest with
      | nil => rw [same]
      | cons =>
        have length := congrArg List.length names
        simp [Param.program] at length
  refine ⟨c,one,named,live,?_⟩
  intro h r args pre
  let s : Flow.World := ⟨h,[],r⟩
  exact ((all s r args pre).allRuns _ _ (Param.invocation cmds s r args)).1

theorem Param.module_iff (src : String) (cmds : List Param.Command) (cs : Contracts) :
    ModuleResult src (Param.program cmds) cs ↔
      Flow.parse src = .ok (Param.program cmds) ∧ ∃ c, cs = [c] ∧ Param.Meets cmds c := by
  refine ⟨fun h => ⟨h.binding,Param.required h⟩,?_⟩
  rintro ⟨bind,c,rfl,ok⟩
  exact (Param.verified ok).result bind

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.verified
#print axioms JsProof.JSCert.Source.Param.invocation
#print axioms JsProof.JSCert.Source.Param.required
#print axioms JsProof.JSCert.Source.Param.module_iff
