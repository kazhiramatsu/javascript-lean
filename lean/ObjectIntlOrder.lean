import ObjectIntlGetString

/-!
Observable constructor option order. Read and conversion are separate
operations with a shared heap, allowing both ordinary getters and a
forwarding Proxy. Unsupported replies have no trace. The accepted normal
fragment uses defaults, finite string choices and a small set of known
valid Unicode locale types and DateTimeFormat component values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Order
open Values (Text)

def supported : Service → Bool
  | .list | .relative | .segmenter | .number | .plural | .duration | .dateTime => true
  | _ => false

/-- The two Unicode extension values below are well-formed type subtags
    regardless of locale-data availability. The unobserved resolved value
    need not equal an unsupported requested value. -/
def dateValue : String → Option String
  | "calendar" => some "gregory"
  | "numberingSystem" => some "latn"
  | "timeZone" => some "UTC"
  | "hourCycle" => some "h24"
  | "weekday" | "era" | "dayPeriod" | "timeZoneName" => some "long"
  | "year" | "month" | "day" | "hour" | "minute" | "second" => some "numeric"
  | "formatMatcher" => some "best fit"
  | _ => none

def accepts (s : Service) (k : String) (v : Text) : Bool :=
  if s = .dateTime ∧ k ≠ "localeMatcher" then
    (dateValue k).any (fun name => decide (v = ascii name))
  else if s = .relative ∧ k = "numberingSystem" then
    decide (v = ascii "abc")
  else if s = .number ∨ s = .plural ∨ s = .duration then false
  else (memberChoices s (field k)).any (fun choices => choices.any (fun name => decide (v = ascii name)))

variable {S : Type}

structure Hooks (S : Type) where
  read : Heap S → String → Option (Outcome S Value)
  ops : Strings.Ops S

inductive Method where
  | defaults | booleanObject | number | text

def how (s : Service) (k : String) (v : Value) : Method :=
  if v = .undef then .defaults
  else if s = .dateTime ∧ k = "hour12" then .booleanObject
  else if s = .dateTime ∧ k = "fractionalSecondDigits" then .number
  else .text

def coerce (s : Service) (ops : Strings.Ops S) (h : Heap S) (k : String) (v : Value) :
    Option (Heap S) := do
  match how s k v with
  | .defaults => return h
  | .booleanObject =>
    let .object _ := v | none
    return h
  | .number =>
    let (.normal n,t) ← Strings.toNumber ops h v | none
    guard (n = .ofNat 3)
    return t
  | .text =>
    let (.normal text,t) ← Strings.toText ops h v | none
    guard (accepts s k text)
    return t

inductive Converted (s : Service) (ops : Strings.Ops S) (h : Heap S)
    (k : String) (v : Value) : Heap S → Prop where
  | defaults : how s k v = .defaults → Converted s ops h k v h
  | truthy : how s k v = .booleanObject → v = .object i → Converted s ops h k v h
  | numeric : how s k v = .number →
      Strings.Coerced ops h v .number ops.codec.asNumber (.normal (.ofNat 3),t) →
      Converted s ops h k v t
  | text : how s k v = .text →
      Strings.Coerced ops h v .string ops.codec.asText (.normal text,t) →
      accepts s k text = true → Converted s ops h k v t

variable {s : Service} {ops : Strings.Ops S} {h t : Heap S} {k : String} {v : Value}

theorem coerced (ok : coerce s ops h k v = some t) : Converted s ops h k v t := by
  unfold coerce at ok
  cases route : how s k v <;> rw [route] at ok
  case defaults =>
    cases ok
    exact .defaults route
  case booleanObject =>
    cases v with
    | object i => cases ok; exact .truthy route rfl
    | _ => cases ok
  case number =>
    obtain ⟨⟨ans,u⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    cases ans with
    | normal n =>
      change (do guard (n = .ofNat 3); pure u) = some t at rest
      rw [guard] at rest
      split at rest
      next eq =>
        cases rest
        rw [eq] at step
        exact .numeric route (Strings.coerce_iff.mp step)
      next => cases rest
    | _ => cases rest
  case text =>
    obtain ⟨⟨ans,u⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    cases ans with
    | normal text =>
      change (do guard (accepts s k text); pure u) = some t at rest
      rw [guard] at rest
      split at rest
      next yes =>
        cases rest
        exact .text route (Strings.coerce_iff.mp step) yes
      next => cases rest
    | _ => cases rest

end JsProof.Objects.Intl.Options.Order
