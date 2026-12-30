import ObjectTemporalRejectTextLong
import Test262TemporalRejectStrings

/-!
A duration-taking method converts its string as a duration even
when its receiver is a date or time. Other sites use their own ISO
grammar. Large decimal inputs are justified symbolically, without
a replay-size cap on the grammar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalRejectStrings.lexAll

def factory : Site := ⟨.duration,.fromString⟩

def usesDuration (s : Site) :=
  match s.op with
  | .add | .subtract => true
  | _ => decide (s.family = Family.duration)

def permitted (s : Site) :=
  match s.family,s.op with
  | _,.fromString | Family.dateTime,.compare | .date,.add | .time,.add | .time,.subtract => true
  | _,_ => false

inductive InputText where
  | literal (x : Text)
  | digits (time : Bool) (d more u : Nat)
  deriving Lean.ToExpr

def InputText.value : InputText → Text
  | .literal x => x
  | .digits clock d n u => long clock d (n+1) u

def InputText.checked (s : Site) : InputText → Bool
  | .literal x => if usesDuration s then !duration x else RejectStrings.fails s.family x
  | .digits _ d n u => usesDuration s && decide (1 ≤ d ∧ d ≤ 9 ∧ 309 ≤ n ∧ n ≤ 9999)
    && !ISO.decimal u

/-- Both declarative formation and the numeric assertion about the
repeated decimal string are justified on every large-number path. -/
def Origin : InputText → Prop
  | .literal _ => True
  | .digits _ d n _ =>
    (repeated d (n+1)).length = n+1 ∧ n+1 ≤ 10000 ∧
    RejectText.coefficient (repeated d (n+1)) = some (numeral d n d,[]) ∧
    Number.ofNat (numeral d n d) = Number.posInfinity

def mayConvert (s : Site) (x : Text) (env : CalendarId.Host) :=
  if usesDuration s then duration x else RejectStrings.possible env s.family x

theorem excluded {s : Site} {x : InputText} (h : x.checked s = true) :
    Origin x ∧ ∀ env, mayConvert s x.value env = false := by
  cases x with
  | literal arg =>
    refine ⟨trivial,fun env => ?_⟩
    rw [InputText.checked] at h
    rw [mayConvert,InputText.value]
    cases b : usesDuration s <;> rw [b] at h
    · exact RejectStrings.excluded h env
    · simpa only [Bool.false_eq_true,ite_false,ite_true,Bool.not_eq_true'] using h
  | digits clock d n u =>
    simp only [InputText.checked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    obtain ⟨⟨uses,pos,small,big,limit⟩,stop⟩ := h
    refine ⟨⟨List.length_replicate, Nat.succ_le_succ limit,?_,
      RejectText.infinity pos big⟩,?_⟩
    · simpa only [List.append_nil] using (RejectText.readCoefficient (n := n) (t := []) small rfl)
    intro env
    rw [mayConvert,ite_eq_left uses,InputText.value]
    exact RejectText.long_invalid pos small big stop clock

structure Entry where
  arg : InputText
  action : Attempt
  deriving Lean.ToExpr

inductive Body where
  | statements (items : List Entry)
  | loop (rows : List Row)
  deriving Lean.ToExpr

structure Program where
  site : Site
  binding : Option Fixture
  body : Body
  deriving Lean.ToExpr

def eligible : Row → Bool
  | .single x => !duration x
  | _ => false

def bodyOK (p : Program) : Bool :=
  match p.body with
  | .statements xs => !xs.isEmpty && xs.all (fun e =>
    e.action.admitted p.site p.binding && e.arg.checked p.site)
  | .loop xs => decide (p.site.family = .duration ∧ p.site.op = .fromString) &&
    p.binding.isNone && !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all eligible

def check (p : Program) :=
  permitted p.site && p.site.target.admitted && TemporalInvalid.prepared p.site p.binding && bodyOK p

end JsProof.Test262.TemporalRejectText
