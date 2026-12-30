import ObjectTemporalLocaleFormatHost
import Test262TemporalStringPrecisionCall
import Test262StringCallScripts

/-!
Keep the source arguments of the reference formatter independent
of the arguments to the Temporal method. Equality is derived from the
normalized requests. Neither rendered strings nor a host locale table
are needed for this comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

inductive Bag where
  | absent | missing | emptyNull | iso | zoned
  | date (style : Option Style) | time (style : Option Style)
  | onDate (part : LocaleFormat.Part) (style : Option Style)
  | onTime (part : LocaleFormat.Part) (style : Option Style)
  | both
  deriving DecidableEq, Lean.ToExpr

def Bag.options : Bag → LocaleFormat.Options
  | .iso => {iso := true}
  | .zoned => LocaleFormat.explicitUTC
  | .date style => {dateStyle := style}
  | .time style => {timeStyle := style}
  | .onDate p s => {dateStyle := s, components := [p]}
  | .onTime p s => {timeStyle := s, components := [p]}
  | .both => {dateStyle := some .full, timeStyle := some .full}
  | _ => {}

inductive LocaleArg where
  | absent | missing | emptyArray | en | enGregory
  deriving DecidableEq, Lean.ToExpr

def LocaleArg.language : LocaleArg → Language
  | .en => .english
  | .enGregory => .gregorianEnglish
  | _ => .system

structure Formatter where
  locale : LocaleArg
  bag : Bag
  asInstant : Bool
  deriving Lean.ToExpr

def Formatter.request (a : Formatter) (v : Payload) : Option Request := do
  let f ← if a.asInstant then do
      guard (v.family = .zonedDateTime)
      pure Family.instant
    else do
      guard (v.family ≠ .zonedDateTime ∧ v.family ≠ .duration)
      pure v.family
  create f a.locale.language a.bag.options

inductive Expected where
  | typed | reference (a : Formatter)
  deriving Lean.ToExpr

structure Call where
  locale : LocaleArg
  bag : Bag
  result : String
  deriving Lean.ToExpr

structure Program where
  binding : String
  declaredVar : Bool
  input : Input
  calendar : Calendar
  expected : Expected
  calls : List Call
  deriving Lean.ToExpr

def validBinding (p : Program) : Bool :=
  (if p.declaredVar then decide (p.binding = "duration" ∧ p.input.family = .duration) else true) &&
  match p.calendar with
  | .iso => true
  | .gregory => false
  | .resolved lang =>
    decide (p.input.args.length = 2 ∧ (p.input.family = .monthDay ∨ p.input.family = .yearMonth)) &&
      match p.expected with
      | .reference a => decide (a.locale.language = lang)
      | _ => false

def agree (v : Payload) (q : Request) : Expected → Bool
  | .typed => true
  | .reference a => decide (a.request v = some q)

def Call.request (a : Call) (f : Family) :=
  create f a.locale.language a.bag.options

def Call.ok (v : Payload) (c : Calendar) (e : Expected) (a : Call) :=
  a.request v.family |>.any (fun q => LocaleFormat.accepts v.family c q && agree v q e)

def check (p : Program) :=
  validBinding p && p.input.evaluate.any (fun v => p.calls.all (Call.ok v p.calendar p.expected))

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

theorem request (env : Host) (ok : a.ok v c e = true) :
    ∃ q, a.request v.family = some q ∧ LocaleFormat.compatible env v.family c q ∧
      ∀ ref, e = .reference ref → ref.request v = some q := by
  unfold Call.ok at ok
  cases made : a.request v.family with
  | none => rw [made] at ok; cases ok
  | some plan =>
    rw [made] at ok
    obtain ⟨ready,matchPlan⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨_,rfl,LocaleFormat.compatible_of_accepts env ready,?_⟩
    intro ref eq
    subst e
    exact of_decide_eq_true matchPlan

def printed (env : Host) (e : Expected) (v : Payload) (out : Text) :=
  match e with
  | .typed => StringCalls.typeName (.text out) = "string"
  | .reference a => ∃ q, a.request v = some q ∧
      out = format env q (if a.asInstant then target v else v)

theorem agreement (env : Host) (same : ∀ ref, e = .reference ref → ref.request v = some q) :
    printed env e v (format env q v) := by
  cases e with
  | typed => rfl
  | reference ref =>
    refine ⟨q,same ref rfl,?_⟩
    cases ref.asInstant <;> cases v <;> rfl

end JsProof.Test262.TemporalLocaleFormat
