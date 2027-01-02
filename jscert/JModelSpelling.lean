import JModelBoundProgram

/-!
Check a proposed character stream against the whole input before the
parser runs. A mismatch blocks the continuation. There is no additional
assumption about decoding strings or the injectivity of the rendering.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ReadProgram
variable {T W Q R P A B : Type} {render : T → String} {cs ts : T}
  {input : String} {parse : T → Option P} {code : P → Flow.Linear.Code W A}
  {s t : W} {p : P} {v : A}

def spelled (render : T → String) (cs : T) (input : String) : JsProof.Result T :=
  if input = render cs then .ok cs else reject "syntax" "Source text does not match the supplied character stream."

theorem spelling : spelled render cs input = .ok ts ↔ input = render cs ∧ cs = ts := by
  rw [spelled]
  by_cases eq : input = render cs
  · rw [ite_eq_left eq]
    exact ⟨fun a => ⟨eq,Except.ok.inj a⟩,fun a => congrArg Except.ok a.2⟩
  · rw [ite_eq_right eq]
    exact ⟨fun a => (by cases a),fun a => False.elim (eq a.1)⟩

theorem blocked_spelling {sys : Flow.System W Q R} {next : P → A → Flow.Plan W Q R B}
    {b : B} (diff : input ≠ render cs) :
    ¬ Flow.Runs sys (resume (spelled render cs) parse code input next) s b t := by
  intro ok
  obtain ⟨_,_,read,_⟩ := Flow.Runs.bind_iff.mp ok
  obtain ⟨_,lex,_⟩ := decode_iff.mp read
  exact diff (spelling.mp lex).1

theorem actual_spelled :
    Trace (actual (spelled render cs) parse code input) s (p,v) t ↔
      input = render cs ∧ parse cs = some p ∧ Trace (code p) s v t := by
  rw [actual_iff]
  constructor
  · rintro ⟨⟨_,lex,parsed⟩,run⟩
    obtain ⟨eq,rfl⟩ := spelling.mp lex
    exact ⟨eq,parsed,run⟩
  · exact fun ⟨eq,parsed,run⟩ => ⟨⟨cs,spelling.mpr ⟨eq,rfl⟩,parsed⟩,run⟩

end JsProof.JSCert.Registered.ReadProgram
