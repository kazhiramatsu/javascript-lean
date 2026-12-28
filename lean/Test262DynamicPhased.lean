import Test262DynamicDormant

/-!
An ImportCall in an uncalled function stores its own phase and
specifier. Instantiating the enclosing Script leaves every import host
unchanged. No module or module source needs to exist.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicDormant.Phased

def decode (phase : Phase) (strict : Bool) (source : String) :=
  (DynamicSyntax.tokens strict source).bind (parseWith phase)

def predicts (phase : Phase) (source : String) (closure : Bool) :=
  (decode phase false source).any (fun p => decide (p.expression = closure))

structure Captured (phase : Phase) (strict : Bool) (p : Program) : Prop where
  same : p.body.phase = phase
  normal : Normal strict p
  code : (p.closure strict).code = some (p.form,p.body)
  mode : (p.closure strict).strict = strict

def Observes (phase : Phase) (strict : Bool) (source : String) (closure : Bool) :=
  ∃ ts p, Runtime.Lex.Scanned true true (bytes source) ts ∧
    parseWith phase ts = some p ∧ Captured phase strict p ∧
    (p.final strict).completion = expect closure strict p.id

variable {phase : Phase} {source : String} {closure : Bool}

theorem measured (h : predicts phase source closure = true) :
    ∀ strict, Observes phase strict source closure := by
  unfold predicts at h
  cases found : decode phase false source with
  | none => rw [found] at h; cases h
  | some p =>
    rw [found] at h
    have kind : p.expression = closure := of_decide_eq_true h
    intro strict
    have run : decode phase strict source = some p := by
      rw [decode,DynamicSyntax.same_tokens]
      exact found
    obtain ⟨ts,scan,parsed⟩ := Objects.Assign.bind_some_iff.mp run
    have normal := p.normal strict
    exact ⟨ts,p,DynamicSyntax.tokenized scan,parsed,
      ⟨exact_phase parsed,normal,rfl,rfl⟩,
      normal.completion.trans ((p.exact strict).trans
        (congrArg (fun x => expect x strict p.id) kind))⟩

theorem untouched {strict : Bool} {p : Program} (h : Captured phase strict p)
    {σ : Type} (host : Host σ) (initial : σ) :
    p.eval strict host initial = some (p.final strict,initial) ∧
      (p.final strict).entered = [] ∧
      (p.final strict).functions =
        (environment strict p.duplicate).functions ++ [⟨strict,some (p.form,p.body)⟩] :=
  ⟨h.normal.unused host initial,h.normal.requests,h.normal.stored⟩

theorem exclusive {strict : Bool} {p : Program} {other : Phase}
    (first : Captured phase strict p) (second : Captured other strict p) :
    phase = other := first.same.symm.trans second.same

end JsProof.Test262.DynamicDormant.Phased
