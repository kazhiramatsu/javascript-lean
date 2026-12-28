import Test262StatementTrailRead

/-!
Three forms distinguish an empty completion from a present undefined value. The successful escaped reference depends on a sloppy Script and cannot be used in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementTrail
open GeneratorMeta (key)
open Objects (Object)
open BlockAbrupt (follow)

def Observed : Program → Prop
  | .emptyList n => 0 < n ∧ ∀ strict (g : Object),
      follow (directive strict) (blanks n) g = some (.normal (before strict),g)
  | .skipped => ∀ strict (a : Op) (g : Object),
      follow (directive strict) ((loop a).run 1 true .undef) g =
        some (.normal (some .undef),g)
  | .escapedName n =>
      (visible n).own (key "a") = some (.data .undef true true false) ∧
      (visible n).own (key "let") = some (.fresh (GeneratorMeta.num n)) ∧
      escaped n global = some (.normal (some .undef),visible n)

def check : Program → Bool
  | .emptyList n => decide (0 < n)
  | .skipped => !GeneratorMeta.truth (GeneratorMeta.flag false)
  | .escapedName n => decide (escaped n global = some (.normal (some .undef),visible n))

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | emptyList n =>
    rw [check,Observed,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,fun b o => empty_script b n o⟩,And.left⟩
  | skipped => exact ⟨fun _ => skip_script,fun _ => rfl⟩
  | escapedName n => exact ⟨fun _ => escaped_changes n,fun h => decide_eq_true h.2.2⟩

def allowed (mode : Mode) (strict : Bool) : Bool := !strict || decide (mode = .both)

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧ ∃ ts p, LexedWith lex strict source ts ∧
    read mode ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨?_,ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧ check p = true := by
  obtain ⟨permitted,ts,p,lexed,parsed,observed⟩ := ok
  refine ⟨?_,ts,p,lexed,parsed,check_iff.mpr observed⟩
  intro h
  subst strict
  exact of_decide_eq_true permitted

theorem no_strict_escape (source) : ¬Pass .sloppy true source := by
  intro bad
  cases (replay bad).1 rfl

end JsProof.Test262.StatementTrail
