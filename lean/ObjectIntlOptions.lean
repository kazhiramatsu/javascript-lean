import ObjectIntlConstruction
import ObjectRules

/-!
ECMA-402 (2026) §§9.2.8, 10–19. Ordinary option reads after locale
validation. Resolution option descriptors contribute their properties in
list order. The common number and plural digit reads include the four
Get operations preceding the choice of rounding type. No locale data,
default string rendering or successful return is supplied by this model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
open Values (Text)

def ascii (s : String) : Text := (bytes s).map Char.toNat
def field (s : String) := Key.string (ascii s)

def descriptors : Service → List String
  | .collator => ["collation","numeric","caseFirst"]
  | .dateTime => ["calendar","numberingSystem","hour12","hourCycle"]
  | .relative | .duration | .number => ["numberingSystem"]
  | _ => []

def resolve (s : Service) := "localeMatcher" :: descriptors s

def digits := ["minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
  "minimumSignificantDigits","maximumSignificantDigits","roundingIncrement","roundingMode",
  "roundingPriority","trailingZeroDisplay"]

def components := ["weekday","era","year","month","day","dayPeriod","hour","minute","second",
  "fractionalSecondDigits","timeZoneName"]

def durationUnits := ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"]

def names : Service → List String
  | .locale => ["language","script","region","variants","calendar","collation","firstDayOfWeek",
      "hourCycle","caseFirst","numeric","numberingSystem"]
  | .collator => "usage" :: (resolve .collator ++ ["sensitivity","ignorePunctuation"])
  | .dateTime => resolve .dateTime ++ ["timeZone"] ++ components ++
      ["formatMatcher","dateStyle","timeStyle"]
  | .display => resolve .display ++ ["style","type","fallback","languageDisplay"]
  | .duration => resolve .duration ++ ["style"] ++
      (durationUnits.flatMap fun u => [u,u ++ "Display"]) ++ ["fractionalDigits"]
  | .list => resolve .list ++ ["type","style"]
  | .number => resolve .number ++ ["style","currency","currencyDisplay","currencySign","unit",
      "unitDisplay","notation"] ++ digits ++ ["compactDisplay","useGrouping","signDisplay"]
  | .plural => resolve .plural ++ ["type","notation","compactDisplay"] ++ digits
  | .relative => resolve .relative ++ ["style","numeric"]
  | .segmenter => resolve .segmenter ++ ["granularity"]

def keys (s : Service) := (names s).map field
def language := Value.primitive (.text (ascii "language"))

/-- Earlier reads are restricted to absent options, except that
    DisplayNames needs a valid type before it can reach fallback.
    A rejected guard denotes a missing proof, never a JS exception. -/
def expected (s : Service) (k : Key) : Value :=
  if s = .display ∧ k = field "type" then language else .undef

variable {S A : Type}

/-- The continuation is the rest of initialization. No information about it
    is needed if a getter raises an exception. -/
def inspect (s : Service) (call : Calls S) (i : ObjectId)
    (after : Heap S → Option (Outcome S A)) : List Key → Heap S → Option (Outcome S A)
  | [], h => after h
  | k :: ks, h => do
    let out ← get call h i k (.object i) 2
    out.bind fun v next => do
      guard (v = expected s k)
      inspect s call i after ks next

/-- A first abrupt read and the complete sequence of earlier successful gets.
    Heap changes in both earlier calls and the final getter are retained. -/
inductive Raises (s : Service) (call : Calls S) (i : ObjectId)
    (atKey : Key) (reason : Value) (final : Heap S) : List Key → Heap S → Prop where
  | here : Get call h i atKey (.object i) 2 (.throwValue reason,final) →
      Raises s call i atKey reason final (atKey :: rest) h
  | later : Get call h i k (.object i) 2 (.normal (expected s k),next) →
      Raises s call i atKey reason final rest next →
      Raises s call i atKey reason final (k :: rest) h

variable {s : Service} {call : Calls S} {i : ObjectId} {atKey : Key}
  {reason : Value} {final h : Heap S} {ks : List Key}

theorem Raises.exact (p : Raises s call i atKey reason final ks h)
    (after : Heap S → Option (Outcome S A)) :
    inspect s call i after ks h = some (.throwValue reason,final) := by
  induction p with
  | here hit => rw [inspect,get_iff.mp hit]; rfl
  | later hit _ ih =>
    rw [inspect,get_iff.mp hit]
    simp only [Option.bind_eq_bind,Option.bind_some,Outcome.bind,guard]
    exact ih

theorem Raises.reached (p : Raises s call i atKey reason final ks h) : atKey ∈ ks := by
  induction p with
  | here => exact .head _
  | later _ _ ih => exact .tail _ ih

end JsProof.Objects.Intl.Options
