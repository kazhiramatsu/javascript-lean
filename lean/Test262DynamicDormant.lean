import Test262DynamicDormantProof

/-!
Raw Script entry point. Runtime.tokenize inserts and validates the strict directive before scanning the original bytes. The two modes parse the same tokens, with distinct strictness flags and completion values. No graph, module evaluation or host success is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDormant
def check (source : String) := (decode false source).isSome

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ p, Reads strict source p ∧ Normal strict p

theorem same (strict : Bool) (source : String) :
    decode strict source = decode false source := by
  rw [decode,DynamicSyntax.same_tokens]
  rfl

theorem both {source : String} (h : check source = true) : ∀ strict, Pass strict source := by
  intro strict
  unfold check at h
  cases found : decode false source with
  | none => rw [found] at h; cases h
  | some p => exact ⟨p,decoded ((same strict source).trans found),p.normal strict⟩

theorem pass_iff {strict : Bool} {source : String} :
    Pass strict source ↔ check source = true := by
  refine ⟨?_,fun h => both h strict⟩
  rintro ⟨p,⟨ts,scan,read⟩,_⟩
  rw [check,← same strict,decode,scan]
  change (parse ts).isSome = true
  rw [read]
  rfl

theorem Pass.evidence {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p, Runtime.Lex.Scanned true true (bytes source) ts ∧
      parse ts = some p ∧ Normal strict p := by
  obtain ⟨p,read,ok⟩ := h
  obtain ⟨ts,scan,parsed⟩ := read.scanned
  exact ⟨ts,p,scan,parsed,ok⟩

-- The proposal identifies the completion kind only. Check that kind
-- against the program and keep the strict directive in declarations.
def Program.expression (p : Program) : Bool :=
  match p.form.place with
  | .expression => true
  | _ => false

def expect (closure strict : Bool) (id : Nat) : Option Result :=
  if closure then some (.function id) else if strict then some .directive else none

theorem Program.exact (p : Program) (strict : Bool) :
    p.value strict = expect p.expression strict p.id := by
  unfold value expression expect
  cases p.form.place <;> rfl

def predicts (source : String) (closure : Bool) :=
  (decode false source).any (fun p => decide (p.expression = closure))

def Observes (strict : Bool) (source : String) (closure : Bool) :=
  ∃ p, Reads strict source p ∧ Normal strict p ∧
    (p.final strict).completion = expect closure strict p.id

theorem measured {source closure} (h : predicts source closure = true) :
    ∀ strict, Observes strict source closure := by
  unfold predicts at h
  cases found : decode false source with
  | none => rw [found] at h; cases h
  | some p =>
    rw [found] at h
    have eq : p.expression = closure := of_decide_eq_true h
    intro strict
    exact ⟨p,decoded ((same strict source).trans found),p.normal strict,
      (p.normal strict).completion.trans ((p.exact strict).trans
        (congrArg (fun x => expect x strict p.id) eq))⟩

end JsProof.Test262.DynamicDormant
