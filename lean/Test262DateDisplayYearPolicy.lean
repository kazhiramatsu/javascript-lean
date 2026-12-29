import ObjectDateCanonical
import ObjectDateDisplayYear
import Test262DateDisplayRealm
import Test262DateDisplayYearField

/-!
The clock-free styles work for every implementation name. The full
display accepts any constructor of timezone names whose output fits a
String. Emitting no parenthesized suffix is a separate direct witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.DateDisplayYear
open Objects Objects.Dates
open Display (Style Fields spell)
open Values (Text)

structure Row where
  method : Style
  input : Text
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Row
abbrev Names := Int → Option Text

inductive Policy : Bool → Names → Prop where
  | independent (names : Names) : Policy false names
  | omitted : Policy true (fun _ => none)
  | supplied (names : Names) :
      (∀ n f, (Epoch.finite n).Valid → Display.fields n = some f →
        Text.Representable (spell f (names n) .full)) → Policy true names

def supports : Bool → Style → Bool
  | false,.calendar | false,.universal | true,.full => true
  | _,_ => false

def Row.ok (zone : Bool) (r : Row) : Bool :=
  match Canonical.parse r.input with
  | some (.finite n) => (Display.fields n).any fun f =>
      supports zone r.method && Display.plain f && Strings.allowed (spell f none r.method) &&
        decide (f.year = r.expected)
  | _ => false

def checkAs (zone : Bool) (p : Program) := p.all (Row.ok zone)

variable {zone : Bool} {names : Names} {n : Int} {f : Fields} {r : Row} {m : Style}

theorem fits (host : Policy zone names) (style : supports zone m = true)
    (valid : (Epoch.finite n).Valid) (got : Display.fields n = some f)
    (basic : Strings.allowed (spell f none m) = true) :
    Display.hasYear m = true ∧ Strings.allowed (spell f (names n) m) = true := by
  cases host with
  | independent => cases m <;> first | exact ⟨rfl,basic⟩ | cases style
  | omitted => cases m <;> first | exact ⟨rfl,basic⟩ | cases style
  | supplied names condition =>
    cases m with
    | full => exact ⟨rfl,Strings.allowed_iff.mpr (condition n f valid got)⟩
    | _ => cases style

structure Computed (names : Names) (r : Row) (n : Int) (f : Fields) : Prop where
  source : Canonical.Parsed r.input (.finite n)
  display : Display.render r.method (names n) (.finite n) = some (spell f (names n) r.method)
  selected : ∀ tz, Strings.FieldPrefix.Fourth (spell f tz r.method) f.year
  expected : f.year = r.expected

theorem computed (host : Policy zone names) (ok : Row.ok zone r = true) :
    ∃ n f, Computed names r n f := by
  unfold Row.ok at ok
  cases input : Canonical.parse r.input with
  | none => rw [input] at ok; cases ok
  | some e =>
    rw [input] at ok
    cases e with
    | invalid => cases ok
    | finite n =>
      dsimp only at ok
      cases got : Display.fields n with
      | none => rw [got] at ok; cases ok
      | some f =>
        rw [got] at ok
        change (supports zone r.method && Display.plain f &&
          Strings.allowed (spell f none r.method) && decide (f.year = r.expected)) = true at ok
        rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨style,plain⟩,allowed⟩,same⟩ := ok
        have src := Canonical.parsed input
        obtain ⟨dated,legal⟩ := fits host style src.valid got allowed
        refine ⟨n,f,src,?_,Display.fourth_year plain dated,same⟩
        rw [Display.render,got]
        change (if Strings.allowed (spell f (names n) r.method) then
          some (spell f (names n) r.method) else none) = _
        rw [ite_eq_left legal]

end JsProof.Test262.DateDisplayYear
