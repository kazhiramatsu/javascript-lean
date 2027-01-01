import FlowAsyncRejectProgram

/-! All heap parameters are framed. The synchronous count and observer
    contract are proved equivalent to the complete VM trace, so the
    bad-assertion branches can also be exercised independently. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncDelegate (Assertion)
variable {p : AsyncReject.Program}

def Success (p : AsyncReject.Program) : Prop := ∀ h, ∃ f c s t, Execution h p f c s t

theorem success_iff : Success p ↔ p.Passes := by
  constructor
  · intro ok
    obtain ⟨f,c,s,t,run⟩ := ok {extra := {}}
    exact ⟨f,c,s,t,execution_iff.mp run⟩
  · rintro ⟨f,c,s,t,run⟩ _
    exact ⟨f,c,s,t,execution_iff.mpr run⟩

theorem program_iff : p.check = true ↔ Success p := p.check_iff.trans success_iff.symm

theorem contract_iff : Success p ↔ p.Contract := success_iff.trans p.passes_iff

theorem failure (count : (Assertion.counter 1 p.expectedCount).holds = true)
    (wrong : p.expected = .typeError) (h : Store) :
    ∃ r t, Runs vm (run p) (initial h) r ⟨h,t,[]⟩ ∧
      t.tasks.unhandled = AsyncReject.unhandled p.listener p.source.base false ∧
      r.history.filterMap (notice p.listener) = AsyncReject.reports p.listener false ∧
      ¬ Success p := by
  let c := AsyncReject.observed p.expected
  have retryFails : retry c = false := by unfold c; rw [wrong]; rfl
  obtain ⟨s,t,launched,steps,done⟩ := AsyncReject.total p.source p.listener (retry c)
  have r : Reached p (AsyncReject.active p) c s t :=
    ⟨AsyncReject.started _,(AsyncReject.sync_iff p).mpr count,AsyncReject.result _ _,launched,steps⟩
  refine ⟨⟨_,_,_,_⟩,t,run_iff.mpr ⟨_,r,rfl,rfl⟩,?_,?_,?_⟩
  · rw [done.pending,retryFails]
  · change ((schedule p c).map Step.turn).filterMap _ = _
    rw [reports,schedule,AsyncReject.notifications,retryFails]
  · intro ok
    have must := (contract_iff.mp ok).2
    cases wrong.symm.trans must

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncReject.lexAll strict effective ts ∧
    AsyncReject.parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {raw : String} : Pass strict raw ↔ AsyncReject.Pass strict raw :=
  ⟨fun ⟨ts,p,l,r,ok⟩ => ⟨ts,p,l,r,success_iff.mp ok⟩,
   fun ⟨ts,p,l,r,ok⟩ => ⟨ts,p,l,r,success_iff.mpr ok⟩⟩

theorem pass {src header body : String} {tokens : AsyncReject.Tokens} {p : AsyncReject.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : AsyncReject.lexAll body = .ok tokens) (parsed : AsyncReject.parse tokens = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith _ bind comment tokenized strict,parsed,program_iff.mp checked⟩

theorem Pass.effects {strict : Bool} {raw : String} (ok : Pass strict raw) (h : Store) :
    ∃ ts p f c s t, LexedWith AsyncReject.lexAll strict raw ts ∧
      AsyncReject.parse ts = some p ∧ Execution h p f c s t ∧
      AsyncDelegateComposition.Drains h s (schedule p c) t ∧ AsyncReject.Post p f c s t := by
  obtain ⟨ts,q,l,r,checked⟩ := ok
  obtain ⟨f,c,s,t,trace⟩ := checked h
  exact ⟨ts,q,f,c,s,t,l,r,trace,execution_fifo trace,AsyncReject.effects (execution_iff.mp trace)⟩

end JsProof.Test262.AsyncRejectComposition
