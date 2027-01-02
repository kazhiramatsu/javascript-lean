import JModelAsyncMachine

/-!
Small instructions used by the immutable buffer clients. Queries do
not replace the current world. Updates commit the next world only on
success, leaving the continuation free to inspect it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableMachine
open Test262
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
variable {S A B P T W Q R K : Type} {s t : S} {a : A} {b : B}

def ask (lookup : S → Option A) : Code S A :=
  .read fun h => match lookup h with
  | none => .blocked "expected input"
  | some v => .done v

def put (update : S → Option S) : Code S Unit :=
  .read fun h => match update h with
  | none => .blocked "unexpected completion"
  | some next => .write next (.done ())

theorem query {lookup : S → Option A} :
    Ends (ask lookup) s a t ↔ lookup s = some a ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,ask,effect]
  cases lookup s with
  | none => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => nomatch h⟩
  | some x =>
    change some (x,s) = _ ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

theorem update {f : S → Option S} :
    Ends (put f) s () t ↔ f s = some t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,put,effect]
  cases f s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some x =>
    change some ((),x) = _ ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨And.right,fun eq => ⟨rfl,eq⟩⟩

theorem next {p : Code S Unit} {q : Code S B} :
    Ends (p.bind fun _ => q) s b t ↔ ∃ u, Ends p s () u ∧ Ends q u b t := by
  rw [AsyncMachine.bind]
  exact ⟨fun ⟨(),u,one,two⟩ => ⟨u,one,two⟩,fun ⟨u,one,two⟩ => ⟨(),u,one,two⟩⟩

theorem action {step : Flow.Effect.Step S A} {reason : String} :
    Ends (.action step reason) s a t ↔ step s = some (a,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,Flow.Linear.action]

/-- Preserve the exact observed result and the profile selected by the parser. -/
theorem source {sys : Flow.System W Q R} {w : W} {lex : String → JsProof.Result T}
    {parse : T → Option P} {strict : Bool} {src : String} {pick : P → K} {key : K}
    {run proof : P → A → Prop} (correct : ∀ {p a}, proof p a ↔ run p a) :
    (∃ ts p a, LexedWith lex strict src ts ∧ parse ts = some p ∧ run p a ∧ pick p = key) ↔
      Accepted sys w lex parse strict src (fun p => pick p = key ∧ ∃ a, proof p a) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,a,h,r,d,k⟩ => ⟨ts,p,h,r,k,a,correct.mpr d⟩,
    fun ⟨ts,p,h,r,k,a,d⟩ => ⟨ts,p,a,h,r,correct.mp d,k⟩⟩

end JsProof.JSCert.Registered.ImmutableMachine
