import FlowRules

/-!
Composition at closure boundaries. A call sees the shared store after
argument evaluation, the effective receiver and an independent parameter
frame. Its result retains every heap write even when it throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

variable {sys : Machine} {s t : World} {out : Reply} {fn : Closure} {args : List Val}
  {body : Action Val} {m : Module} {id : Nat} {receiver : Val} {allow : Permission}

def Closure.start (fn : Closure) (args : List Val) (h : Heap) (receiver : Val := .undef) : World :=
  ⟨h,Env.params fn.params args :: fn.frames,fn.effective receiver⟩

theorem Runs.arrow (m : Module) (ps stmts name) :
    Runs sys (eval m (.arrow ps stmts name)) s (.ok (.object s.heap.nodes.length))
      (Closure.allocate s ps stmts name) := by
  apply Runs.value
  rw [evaluate]
  apply Runs.rvalue
  exact .read (.write .done)

theorem Runs.function (m : Module) (binding ps stmts name) :
    Runs sys (eval m (.function binding ps stmts name)) s (.ok (.object s.heap.nodes.length))
      (Closure.ordinary s binding ps stmts name) := by
  apply Runs.value
  rw [evaluate]
  apply Runs.rvalue
  exact .read (.write .done)

theorem Closure.ordinary_fresh (s : World) (binding ps stmts name) :
    (ordinary s binding ps stmts name).heap.nodes.length = s.heap.nodes.length + 2 := by
  simp [ordinary,register,Objects.Heap.allocate]

theorem Runs.enterClosure :
    Runs sys (fn.enter args body receiver) s out t ↔
      ∃ u, Runs sys body (fn.start args s.heap receiver) out u ∧ t = {s with heap := u.heap} := by
  rw [Closure.enter, Runs.read_iff, Runs.write_iff, Runs.bind_iff]
  constructor
  · rintro ⟨a,u,ran,rest⟩
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp rest))
    exact ⟨u,ran,eq.symm⟩
  · rintro ⟨u,ran,rfl⟩
    exact ⟨_,_,ran,.read (.write .done)⟩

theorem Runs.closure_restore (ran : Runs sys (fn.enter args body receiver) s out t) :
    t.frames = s.frames ∧ t.receiver = s.receiver := by
  obtain ⟨_,_,rfl⟩ := Runs.enterClosure.mp ran
  exact ⟨rfl,rfl⟩

theorem wp.enterClosure {post : Post World Reply} :
    wp sys (fn.enter args body receiver) post s ↔
      wp sys body (fun r u => post r {s with heap := u.heap}) (fn.start args s.heap receiver) := by
  constructor
  · rintro ⟨r,t,ran,ok⟩
    obtain ⟨u,inside,rfl⟩ := Runs.enterClosure.mp ran
    exact ⟨_,_,inside,ok⟩
  · rintro ⟨r,u,inside,ok⟩
    exact ⟨_,_,Runs.enterClosure.mpr ⟨_,inside,rfl⟩,ok⟩

theorem Module.dynamic {i : Nat} (fresh : Module.callableAt m i = none) :
    Module.functionAt m i = none ∧ Module.nativeAt m i = none := by
  rw [Module.callableAt] at fresh
  cases f : Module.functionAt m i with
  | some => rw [f] at fresh; cases fresh
  | none =>
    rw [f] at fresh
    refine ⟨rfl,?_⟩
    cases n : Module.nativeAt m i with
    | some => rw [n] at fresh; cases fresh
    | none => rfl

theorem Runs.closure_iff (fresh : Module.callableAt m id = none)
    (found : closureAt s.heap id = some fn) :
    Runs (system m allow) (.send (.invoke id receiver args)) s out t ↔
      allow (.invoke id receiver args) s ∧
      ∃ u, Runs (system m allow) (Act.finishCall (execList m fn.body))
        (fn.start args s.heap receiver) out u ∧ t = {s with heap := u.heap} := by
  obtain ⟨f,n⟩ := Module.dynamic fresh
  rw [Runs.send_iff]
  apply and_congr_right
  intro _
  change Runs _ (expand m (.invoke id receiver args)) _ _ _ ↔ _
  rw [expand,f,n]
  dsimp only
  rw [Runs.read_iff,found]
  exact Runs.enterClosure

theorem Runs.guarded_closure {cs : Contracts} (fresh : Module.callableAt m id = none)
    (found : closureAt s.heap id = some fn) :
    Runs (guarded m cs) (.send (.invoke id receiver args)) s out t ↔
      ∃ u, Runs (guarded m cs) (Act.finishCall (execList m fn.body))
        (fn.start args s.heap receiver) out u ∧ t = {s with heap := u.heap} := by
  rw [guarded,Runs.closure_iff fresh found,permit,(Module.dynamic fresh).1]
  exact and_iff_right trivial

end JsProof.Flow
