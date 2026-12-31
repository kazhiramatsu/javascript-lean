import ObjectIntlTemporalOverlapRequest
import ObjectIntlDateAccess
import Test262Reflexivity

/-!
Temporal CreateDateTimeFormat and AdjustDateTimeStyleFormat. Determine
applicability before rendering. Rematching uses the compatible options
only. The localized effect of best fit is supplied separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open DateConflict (Field)
open TemporalOverlap (allowed)
open Values (Text)
open Options (ascii)

inductive Style where
  | full | long | medium | short
  deriving Repr, DecidableEq, Lean.ToExpr

def Style.name : Style → String
  | .full => "full"
  | .long => "long"
  | .medium => "medium"
  | .short => "short"

def styles : List Style := [.full,.long,.medium,.short]

inductive Request where
  | date (d : Style)
  | time (t : Style)
  | both (d t : Style)
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.day : Request → Option Style
  | .date d | .both d _ => some d
  | _ => none

def Request.clock : Request → Option Style
  | .time t | .both _ t => some t
  | _ => none

def zone := "Pacific/Apia"

def Request.entries (r : Request) : Digits.Access.Entries :=
  let named := fun k s => (k,DateConflict.txt (ascii s))
  r.day.toList.map (fun d => named "dateStyle" d.name) ++
    r.clock.toList.map (fun t => named "timeStyle" t.name) ++ [named "timeZone" zone]

-- Locale data profiles use en-US date styles and a 12-hour clock.
-- A localized zone appears in the full and long base time styles.
def Style.dates : Style → List Field
  | .full => [.weekday,.year,.month,.day]
  | _ => [.year,.month,.day]

def Style.times : Style → List Field
  | .full | .long => [.period,.hour,.minute,.second,.zone]
  | .medium => [.period,.hour,.minute,.second]
  | .short => [.period,.hour,.minute]

def Request.base (r : Request) :=
  (r.day.map Style.dates).getD [] ++ (r.clock.map Style.times).getD []

def applicable (s : Shape) (r : Request) :=
  match s with
  | .dateTime => true
  | .time => r.clock.isSome
  | _ => r.day.isSome

structure Plan where
  rematch : Bool
  fields : List Field
  deriving DecidableEq, Repr, Lean.ToExpr

def adjust (s : Shape) (r : Request) : Plan :=
  if r.base.all (allowed s).contains then ⟨false,r.base⟩
  else ⟨true,(allowed s).filter r.base.contains⟩

def project (s : Shape) (r : Request) : Option Plan :=
  if applicable s r then some (adjust s r) else none

theorem missing (s : Shape) (r : Request) : project s r = none ↔ applicable s r = false := by
  rw [project]
  cases b : applicable s r with
  | false => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | true => exact ⟨nofun,nofun⟩

theorem retained {r : Request} (yes : r.base.all (allowed s).contains = true) :
    adjust s r = ⟨false,r.base⟩ := by rw [adjust,yes];rfl

theorem rematched {r : Request} (yes : r.base.all (allowed s).contains = false) :
    adjust s r = ⟨true,(allowed s).filter r.base.contains⟩ := by rw [adjust,yes];rfl

theorem short (s : Shape) :
    (project s (.date .short)).map Plan.fields =
    (TemporalOverlap.project .short (.plain s)).map TemporalOverlap.Plan.fields := by cases s <;> rfl

theorem long (s : Shape) :
    (project s (.time .long)).map Plan.fields =
    (TemporalOverlap.project .long (.plain s)).map TemporalOverlap.Plan.fields := by cases s <;> rfl

def relevant (s : Shape) (r : Request) : List Field :=
  match s with
  | .dateTime => r.day.toList.flatMap Style.dates ++
      r.clock.toList.flatMap (fun (t : Style) => t.times.filter (· != .zone))
  | .time => r.clock.toList.flatMap (fun (t : Style) => t.times.filter (· != .zone))
  | .date => r.day.toList.flatMap Style.dates
  | .monthDay => [.month,.day]
  | .yearMonth => [.year,.month]

end JsProof.Objects.Intl.TemporalStyle
