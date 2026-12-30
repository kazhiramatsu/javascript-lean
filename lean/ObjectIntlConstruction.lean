import ObjectIntl
import ObjectConstructorRealm

/-!
ECMA-402 (2026) §§10–19. NewTarget dispatch precedes locale and option processing.
An absent NewTarget is allowed only for the three callable constructors. The
continuation leaves legacy chaining and locale-data work to the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl
inductive Service where
  | collator | dateTime | display | duration | list | locale | number | plural | relative | segmenter
  deriving DecidableEq, Repr, Lean.ToExpr

def Service.name : Service → String
  | .collator => "Collator"
  | .dateTime => "DateTimeFormat"
  | .display => "DisplayNames"
  | .duration => "DurationFormat"
  | .list => "ListFormat"
  | .locale => "Locale"
  | .number => "NumberFormat"
  | .plural => "PluralRules"
  | .relative => "RelativeTimeFormat"
  | .segmenter => "Segmenter"

def Service.parse : String → Option Service
  | "Collator" => some .collator
  | "DateTimeFormat" => some .dateTime
  | "DisplayNames" => some .display
  | "DurationFormat" => some .duration
  | "ListFormat" => some .list
  | "Locale" => some .locale
  | "NumberFormat" => some .number
  | "PluralRules" => some .plural
  | "RelativeTimeFormat" => some .relative
  | "Segmenter" => some .segmenter
  | _ => none

theorem Service.roundTrip (s : Service) : Service.parse s.name = some s := by cases s <;> rfl

def Service.requiresNew : Service → Bool
  | .collator | .dateTime | .number => false
  | _ => true

variable {S A : Type}

def invoke (s : Service) (active : ObjectId) (newTarget : Option ObjectId)
    (receiver : Value) (args : List Value) (h : Heap S)
    (k : ObjectId → Value → List Value → Heap S → Option (Outcome S A)) :
    Option (Outcome S A) :=
  match newTarget with
  | some target => k target receiver args h
  | none => if s.requiresNew then some (.typeError,h) else k active receiver args h

def RejectsCall (s : Service) (active : ObjectId) (self : Value)
    (args : List Value) (h : Heap S) : Prop :=
  ∀ (B : Type) (k : ObjectId → Value → List Value → Heap S → Option (Outcome S B)),
    invoke s active none self args h k = some (.typeError,h)

theorem rejectsCall_iff {s : Service} {active : ObjectId} {self : Value}
    {args : List Value} {h : Heap S} :
    RejectsCall s active self args h ↔ s.requiresNew = true := by
  constructor
  · intro all
    have denied := all Unit (fun _ _ _ _ => none)
    cases eq : s.requiresNew with
    | true => rfl
    | false => rw [invoke,eq] at denied; cases denied
  · intro required B k
    rw [invoke,required]; rfl

theorem no_initialization (s : Service) (requires : s.requiresNew = true) (active : ObjectId)
    (self : Value) (args : List Value) (h : Heap S) : RejectsCall s active self args h :=
  rejectsCall_iff.mpr requires

theorem invoked {s : Service} {active target : ObjectId} {self : Value}
    {args : List Value} {h : Heap S}
    (k : ObjectId → Value → List Value → Heap S → Option (Outcome S A)) :
    invoke s active (some target) self args h k = k target self args h := rfl

/-- A projection of valid, side-effect-free default requests. The Unicode locale
    identifiers below consist solely of an already-canonical language subtag.
    Locale-dependent payloads and non-default options require a separate model. -/
inductive Request where
  | omitted
  | language
  | tag (x : String)
  deriving Repr, Lean.ToExpr, DecidableEq

def Request.allowed : Request → Service → Bool
  | .language, .display => true
  | .tag x, .locale | .tag x, .relative => x == "en" || x == "de"
  | .omitted, .locale | .omitted, .display => false
  | .omitted, _ => true
  | _, _ => false

def register (old : Slots) (id : ObjectId) (s : Service) : Slots :=
  fun i name => if i = id then decide (s.name = name) else old i name

theorem initialized_here (old : Slots) (id : ObjectId) (s : Service) :
    initialized (register old id s) s.name (.object id) = true := by
  rw [initialized,register,ite_eq_left rfl]
  exact decide_eq_true rfl

theorem initialized_other {i id : ObjectId} (ne : i ≠ id) (old : Slots) (s : Service) (x : String) :
    initialized (register old id s) x (.object i) = initialized old x (.object i) := by
  rw [initialized,register,ite_eq_right ne]
  rfl

end JsProof.Objects.Intl
