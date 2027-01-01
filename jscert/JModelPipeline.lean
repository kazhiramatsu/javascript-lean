import FlowVisit
import Test262Source

/-!
Expose a profile's actual lexer and parser to an open machine. The input
header uses the independent comment grammar. A parse rejection carries
an isolated violation. No continuation runs on a rejected source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered
open Flow Test262

variable {W Q R A B T P : Type} {sys : System W Q R} {s t : W}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {strict : Bool} {src body : String} {ast : P} {evidence : P → Prop}

def decode (lexer : String → JsProof.Result T) (parser : T → Option P) (body : String) :
    Plan W Q R P :=
  match lexer body with
  | .error _ => .blocked "unsupported lexical input"
  | .ok ts =>
    match parser ts with
    | none => .blocked "unsupported grammar"
    | some p => .done p

theorem decode_iff : Runs sys (decode lexer parser body) s ast t ↔
    ∃ ts, lexer body = .ok ts ∧ parser ts = some ast ∧ s = t := by
  unfold decode
  cases scan : lexer body with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_,bad,_⟩; cases bad
  | ok tokens =>
    change Runs sys (match parser tokens with
      | none => .blocked "unsupported grammar"
      | some p => .done p) s ast t ↔ _
    cases read : parser tokens with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_,same,eq,_⟩; cases same; rw [read] at eq; cases eq
    | some p =>
      constructor
      · intro h; cases h; exact ⟨_,rfl,read,rfl⟩
      · rintro ⟨_,same,eq,rfl⟩; cases same; rw [read] at eq; cases eq; exact .done

def Accepted (sys : System W Q R) (s : W) (lexer : String → JsProof.Result T)
    (parser : T → Option P) (strict : Bool) (src : String) (fact : P → Prop) : Prop :=
  ∃ header body, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
    wp sys (decode lexer parser body) (fun p t => t = s ∧ fact p) s

theorem accepted_iff :
    Accepted sys s lexer parser strict src evidence ↔
    ∃ ts p, LexedWith lexer strict src ts ∧ parser ts = some p ∧ evidence p := by
  constructor
  · rintro ⟨h,b,eq,grammar,p,t,exec,_,fact⟩
    obtain ⟨ts,read,parsed,_⟩ := decode_iff.mp exec
    exact ⟨_,_,⟨h,b,eq,(headerOK_eq h).trans grammar,read⟩,parsed,fact⟩
  · rintro ⟨ts,p,⟨h,b,eq,header,read⟩,parsed,fact⟩
    exact ⟨h,b,eq,(headerOK_eq h).symm.trans header,p,s,decode_iff.mpr
      ⟨ts,read,parsed,rfl⟩,rfl,fact⟩

/-- Every continuation starts in the untouched world, with the very
AST to which the profile-specific semantic observation applies. -/
theorem Accepted.bind {next : P → Plan W Q R A} {post : Flow.Post W A}
    (ok : Accepted sys s lexer parser strict src evidence)
    (cont : ∀ p, evidence p → wp sys (next p) post s) :
    ∃ header body, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
      wp sys ((decode lexer parser body).bind next) post s := by
  obtain ⟨header,text,source,grammar,read⟩ := ok
  refine ⟨header,text,source,grammar,wp.bind_iff.mpr (read.consequence ?_)⟩
  rintro p _ ⟨rfl,fact⟩
  exact cont p fact

/-- Check a local syntax violation before attempting any evaluation.
An unsupported grammar without a certificate is handled separately. -/
def screen (rejects : Bool) (p : Plan W Q R A) : Plan W Q R (Option A) :=
  if rejects then .done none else p.bind fun a => .done (some a)

def Rejected (violation : Prop) (check : Bool) : Prop :=
  violation ∧ ∀ (W Q R A : Type) (sys : System W Q R) (s : W) (p : Plan W Q R A),
    Runs sys (screen check p) s none s ∧
    (∀ a t, Runs sys (screen check p) s a t → a = none ∧ t = s) ∧
    ∀ q t, ¬ Visits sys.expand (screen check p) s q t

theorem rejected {violation : Prop} {check : Bool}
    (found : check = true) (witness : violation) : Rejected violation check := by
  subst check
  refine ⟨witness,?_⟩
  intro W Q R A machine initial p
  have no : Runs machine (screen true p) initial none initial := .done
  refine ⟨no,fun _ _ run => run.deterministic no,?_⟩
  intro q t seen
  change Visits _ (.done _) _ _ _ at seen
  cases seen

theorem proceed {p : Plan W Q R A} {a : A} :
    Runs sys (screen false p) s (some a) t ↔ Runs sys p s a t := by
  change Runs sys (p.bind _) _ _ _ ↔ _
  constructor
  · intro h
    obtain ⟨v,w,run,done⟩ := Runs.bind_iff.mp h
    have same : Runs sys (.done (some v)) w (some a) t := done
    cases same
    exact run
  · intro h
    exact h.bind .done

end JsProof.JSCert.Registered
