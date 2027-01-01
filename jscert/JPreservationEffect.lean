import JPreservationInspect

/-!
The post-state of a statement belongs to the specification of the
statement. It need not be its input state. Introduction gives an actual
finite run and elimination handles every competing derivation.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def Forces (cfg : Input) (s c p expected : T) : Prop :=
  ∀ {o}, Runs cfg s c p o → o = expected

structure Effect (cfg : Input) (s c p t r : T) : Prop where
  state : StateOK s
  context : Context s c
  source : Source .t_stat p
  statement : Has .t_stat p
  final : StateOK t
  typed : Has .t_state t
  frame : Later s t
  result : Result t r
  witness : Runs cfg s c p (done t r)
  force : Forces cfg s c p (done t r)

variable {cfg : Input} {s c p t r q u v o : T}

theorem Effect.origin (h : Effect cfg s c p t r) : Has .t_state s ∧ Has .t_execution_ctx c := by
  obtain ⟨st,cx,_,_,rfl,rfl,_⟩ := h.witness
  exact ⟨st.property,cx.property⟩

theorem Effect.execution_iff (h : Effect cfg s c p t r) :
    Runs cfg s c p o ↔ o = done t r :=
  ⟨h.force,fun eq => eq.symm ▸ h.witness⟩

theorem Effect.certify (h : Effect cfg s c p t r)
    {st : St} {cx : Ctx} {e : Ext} {out : Out}
    (entry : st.val = s) (ctx : cx.val = c) (code : e.val = p)
    (d : Execution.Derives cfg (.stat st cx e out)) :
    Certified (.stat st cx e out) s c t r := by
  obtain rfl := entry
  obtain rfl := ctx
  obtain rfl := code
  have exact := h.force (run d)
  have terminalResult : Outcome out.val := exact.symm ▸ Outcome.terminated h.final h.result
  exact ⟨entered h.state h.context (.stat h.source),⟨terminalResult.clean,terminalResult⟩,
    exact,h.final,h.context.later h.frame,h.frame,h.result⟩

theorem Effect.deterministic (h : Effect cfg s c p t r) (a : Runs cfg s c p o)
    (b : Runs cfg s c p v) : o = v :=
  (h.force a).trans (h.force b).symm

/-- ES5 12.14. A normal cleanup has no say in the payload. -/
def carry (prior last : T) :=
  if (last.atN 0).tag = "restype_normal" then prior else last

theorem carry_normal (r v : T) : carry r (result "normal" v) = r := by
  exact ite_eq_left rfl

theorem carry_result (saved : Result t r) (l : Later t u) (last : Result u q) :
    Result u (carry r q) := by
  unfold carry
  split
  · exact saved.later l
  · exact last

theorem terminal_cases (h : Result u q) :
    (∃ v, Normal u v ∧ q = result "normal" v) ∨
      ((q.atN 0).tag ≠ "restype_normal" ∧ compute {} "abort" [done u q] = some yes) := by
  cases h with
  | normal hv => exact .inl ⟨_,hv,rfl⟩
  | raised => exact .inr ⟨by change "restype_throw" ≠ "restype_normal"; decide,rfl⟩
  | returned => exact .inr ⟨by change "restype_return" ≠ "restype_normal"; decide,rfl⟩
  | stopped => exact .inr ⟨by change "restype_break" ≠ "restype_normal"; decide,rfl⟩
  | continued => exact .inr ⟨by change "restype_continue" ≠ "restype_normal"; decide,rfl⟩

theorem abort_carries (hu : StateOK u) (hq : Result u q)
    (fire : op {} "abort" [done u q] = yes) : carry r q = q := by
  rcases terminal_cases hq with ⟨x,n,rfl⟩ | ⟨abrupt,_⟩
  · have clean : (done u (result "normal" x)).ok = true :=
      Outcome.clean (.terminated hu (.normal n))
    have cannot : op {} "abort" [done u (result "normal" x)] = no :=
      compute_eq r74 (single_ok clean) rfl
    rw [cannot] at fire
    cases fire
  · exact ite_eq_right abrupt

theorem normal_stored (h : op {} "out_ter" [t,op {} "res_normal" [v]] = done u q) :
    t = u ∧ q = result "normal" v := by
  obtain ⟨eq,out,ok⟩ := unroll_done h
  have raw : op {} "res_normal" [v] = result "normal" v :=
    compute_eq r472 (single_ok (single_arg ok)) rfl
  rw [raw] at out
  exact ⟨eq,out.symm⟩

end JsProof.JSCert.Typed.Invariant.Control
