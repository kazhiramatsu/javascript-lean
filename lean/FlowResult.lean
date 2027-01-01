import FlowContract

/-! The file-level statement consumed by the command line verifier. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

/-- Includes both existence and agreement of every finite evaluation,
without using contracts to decide which executions are possible. -/
structure CorrectCall (m : Module) (cs : Contracts) (id : Nat) (s : World)
    (r : Val) (args : List Val) (c : Contract) : Prop where
  terminates : ∃ n, ∀ k ≥ n, ∃ out t,
    run (expand m) k (.send (.invoke id r args)) s = .done out t ∧ c.ensures s r args out t
  allRuns : ∀ out t, Runs (system m) (.send (.invoke id r args)) s out t →
    c.ensures s r args out t
  calls : ∀ i recv xs t, Visits (expand m) (.send (.invoke id r args)) s (.invoke i recv xs) t →
    ∀ fn, Module.functionAt m i = some fn →
      ∃ d, contractAt cs i = some d ∧ d.name = fn.name ∧ d.pre t.heap recv xs

  /-- Calls and constructor bodies can observe different new.target values.
  Require a precondition on the actual fresh instance before every body. -/
  constructions : ∀ i fresh nt xs t,
    Visits (expand m) (.send (.invoke id r args)) s (.enterNew i fresh nt xs) t →
    ∀ fn, Module.functionAt m i = some fn →
      ∃ d, contractAt cs i = some d ∧ d.name = fn.name ∧ d.pre t.heap (.object fresh) xs

/-- The module is precisely the parsed source. Every declaration has its
own live contract in source order. Preconditions can describe properties
of ordinary objects, aliases and receivers as well as primitive values. -/
structure ModuleResult (source : String) (m : Module) (cs : Contracts) : Prop where
  binding : parse source = .ok m
  nonempty : m ≠ []
  names : cs.map Contract.name = m.map Decl.name
  distinct : (cs.map Contract.name).Nodup
  all : ∀ id fn, Module.functionAt m id = some fn →
    ∃ c, contractAt cs id = some c ∧ c.name = fn.name ∧ c.live m ∧
      ∀ s r args, c.pre s.heap r args → CorrectCall m cs id s r args c

variable {m : Module} {cs : Contracts} {fn : Decl} {c : Contract}
  {id : Nat} {s : World} {r : Val} {args : List Val}

theorem CorrectCall.of_wp
    (w : wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s) :
    CorrectCall m cs id s r args c := by
  refine ⟨w.executable.1,fun _ _ ran => w.result ran,?_,?_⟩
  · intro i recv xs t visit d target
    have allowed : permit m cs (.invoke i recv xs) t := (wp.policy_iff.mp w).2 _ _ visit
    rw [permit,target] at allowed
    exact allowed
  · intro i fresh nt xs t visit d target
    have allowed : permit m cs (.enterNew i fresh nt xs) t := (wp.policy_iff.mp w).2 _ _ visit
    rw [permit,target] at allowed
    exact allowed

theorem Verified.correct (h : Verified m cs)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args) : CorrectCall m cs id s r args c :=
  CorrectCall.of_wp (h.invocation found listed pre)

theorem Verified.result {source : String} (h : Verified m cs)
    (binding : parse source = .ok m) : ModuleResult source m cs := by
  refine ⟨binding,h.nonempty,h.coverage.1,h.coverage.2,?_⟩
  intro i d target
  obtain ⟨contract,hit,sat⟩ := h.lookup target
  exact ⟨contract,hit,sat.named,sat.live,fun _ _ _ pre => h.correct target hit pre⟩

theorem CorrectCall.unique (h : CorrectCall m cs id s r args c) :
    ∃ out t, c.ensures s r args out t ∧
      ∀ other u, Runs (system m) (.send (.invoke id r args)) s other u ↔ other = out ∧ u = t := by
  obtain ⟨n,finish⟩ := h.terminates
  obtain ⟨out,t,hit,ok⟩ := finish n (Nat.le_refl _)
  have ran : Runs (system m) (.send (.invoke id r args)) s out t :=
    run_sound (m := system m) hit
  refine ⟨out,t,ok,?_⟩
  intro other u
  exact ⟨fun eval => eval.deterministic ran,fun ⟨e1,e2⟩ => e1.symm ▸ e2.symm ▸ ran⟩

/-- A usable rule for applications. The precondition is required at the
call site even if the callee has already been verified independently. -/
theorem Contract.apply {post : Post World Reply}
    (body : Satisfies m cs fn c)
    (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args)
    (next : ∀ out t, c.post s.heap r args out t.heap →
      t.frames = s.frames → t.receiver = s.receiver → post out t) :
    wp (guarded m cs) (.send (.invoke id r args)) post s := by
  exact (body.invoke found listed pre).consequence
    (fun out t hit => next out t hit.1 hit.2.1 hit.2.2)

end JsProof.Flow
