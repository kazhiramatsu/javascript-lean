import FlowLink
import FlowSteps

/-!
The linking certificate and the execution use the same list of declarations.
Materializing immutable module bindings changes only the current frame.
An invocation through a named import has the callee's ordinary contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Graph

def extend : Bindings → Frame → Frame
  | [], f => f
  | (x,i) :: more, f => extend more (⟨x,.direct (.object i),false⟩ :: f)

variable {m : Module} {sys : Machine} {h : Heap} {r : Val} {frame : Frame}
  {xs : Bindings} {ss : List Stmt} {o : Exit Unit} {t : World}

theorem install_iff :
    Runs sys (execList m (install xs ++ ss)) ⟨h,[frame],r⟩ o t ↔
    Runs sys (execList m ss) ⟨h,[extend xs frame],r⟩ o t := by
  induction xs generalizing frame with
  | nil => rfl
  | cons x more ih =>
    obtain ⟨name,i⟩ := x
    have fresh : Runs sys (exec m (.declare false name (.lit (.object i)))) ⟨h,[frame],r⟩
        (.ok ()) ⟨h,[⟨name,.direct (.object i),false⟩ :: frame],r⟩ := .read (.write .done)
    rw [install,List.cons_append,extend,← ih]
    constructor
    · intro ran
      rw [execList,Act.bind] at ran
      obtain ⟨a,u,init,tail⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := init.deterministic fresh
      exact tail
    · intro ran
      exact fresh.sequence ran

theorem body_iff {post : Post World Reply} :
    wp sys (Act.finishCall (execList m (install xs ++ ss))) post ⟨h,[frame],r⟩ ↔
    wp sys (Act.finishCall (execList m ss)) post ⟨h,[extend xs frame],r⟩ := by
  rw [Act.finishCall,Act.finishCall,wp.bind_iff,wp.bind_iff]
  constructor
  · rintro ⟨a,u,ran,ok⟩
    exact ⟨a,u,install_iff.mp ran,ok⟩
  · rintro ⟨a,u,ran,ok⟩
    exact ⟨a,u,install_iff.mpr ran,ok⟩

/-- Prove the source body in the resolved module environment. No
synthetic declaration is left for the user to execute in the proof. -/
theorem compiled_body {us : Units} {u : UnitSource} {fn : Decl} {cs : Contracts} {c : Contract} :
    Body m cs (compile us u fn) c ↔
    ∀ h r args, c.pre h r args →
      wp (guarded m cs) (Act.finishCall (execList m fn.body))
        (fun out t => c.post h r args out t.heap)
        ⟨h,[extend (bindings us u fn.params) (Env.params fn.params args)],r⟩ := by
  constructor
  · intro verified h r args pre
    exact body_iff.mp (verified h r args pre)
  · intro verified h r args pre
    exact body_iff.mpr (verified h r args pre)

end Graph

structure GraphResult (files : List Graph.File) (img : Graph.Image) (cs : Contracts) : Prop where
  binding : Graph.link files = .ok img
  linked : Graph.Linked files img
  nonempty : img.code ≠ []
  names : cs.map Contract.name = img.code.map Decl.name
  distinct : (cs.map Contract.name).Nodup
  all : ∀ id fn, Module.functionAt img.code id = some fn →
    ∃ c, contractAt cs id = some c ∧ c.name = fn.name ∧ c.live img.code ∧
      ∀ s r args, c.pre s.heap r args → CorrectCall img.code cs id s r args c

variable {files : List Graph.File} {img : Graph.Image} {cs : Contracts}

theorem Verified.graph (h : Verified img.code cs)
    (binding : Graph.link files = .ok img) : GraphResult files img cs := by
  refine ⟨binding,Graph.link_exact.mp binding,h.nonempty,h.coverage.1,h.coverage.2,?_⟩
  intro i d target
  obtain ⟨contract,hit,sat⟩ := h.lookup target
  exact ⟨contract,hit,sat.named,sat.live,fun _ _ _ pre => h.correct target hit pre⟩

theorem GraphResult.target (g : GraphResult files img cs)
    {u : Graph.UnitSource} {e : Graph.Edge}
    (used : u ∈ img.units) (edge : e ∈ Graph.targets u) :
    let id := Graph.slot img.units e
    ∃ d c, Module.functionAt img.code id = some d ∧
      (e.imported = true → d.exported = true) ∧ contractAt cs id = some c ∧
      c.name = e.target ∧ c.live img.code ∧
      ∀ s r args, c.pre s.heap r args → CorrectCall img.code cs id s r args c := by
  obtain ⟨_,d,found,named,visible⟩ := g.linked.resolved u used e edge
  obtain ⟨c,hit,title,live,ok⟩ := g.all _ _ found
  exact ⟨d,c,found,visible,hit,title.trans named,live,ok⟩

end JsProof.Flow
