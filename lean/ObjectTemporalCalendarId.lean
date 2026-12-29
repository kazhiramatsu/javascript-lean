import ObjectTemporalGuard

/-!
An upper bound on successful calendar identification. A calendar field
may use an AnnotationValue after the ISO goals fail. A date string has
no such fallback. A calendar *inside* an annotation goes directly to
canonicalization and is never recursively parsed as another date.

The bound includes the ca key values and aliases in Unicode CLDR 48,
common/bcp47/calendar.xml. AvailableCalendars is a host parameter.
The theorem below applies to every host within that bound, including
the host with only the mandatory ISO 8601 calendar.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarId
open Values (Text)
open ISO (Tags lowerASCII isoId valueOK)

def names : List String :=
  ["buddhist","chinese","coptic","dangi","ethioaa","ethiopic","ethiopic-amete-alem",
   "gregorian","gregory","hebrew","indian","islamic","islamic-civil","islamic-rgsa",
   "islamic-tbla","islamic-umalqura","islamicc","iso8601","japanese","persian","roc"]

def entries := names.map fun s => s.toByteArray.data.toList.map UInt8.toNat
def known (id : Text) := entries.contains id

structure Host where
  has : Text → Bool
  mandatory : has isoId = true
  upper : ∀ id, has id = true → known id = true

def all : Host := ⟨known,by decide,fun _ h => h⟩

def minimal : Host where
  has id := decide (id = isoId)
  mandatory := by decide
  upper id h := by
    have eq := of_decide_eq_true h
    rw [eq]
    decide

/-- A leading time designator starts AnnotatedTime only when an Hour
    follows. The two decimal digits are necessary for every TimeSpec.
    The bare AnnotationValue path remains independent of this guard. -/
def plausible : Text → Bool
  | [] => false
  | x::xs => ISO.decimal x || x == 43 || x == 45 ||
      (lowerASCII x == 116 && match xs with
        | a::b::_ => ISO.decimal a && ISO.decimal b
        | _ => false)

/-- Deliberately leave the remaining ISO productions unconstrained.
    The necessary conditions suffice for these rejections. -/
def Prefix (src : Text) :=
  plausible src = true ∧ ∃ ns t, ISO.Possible src ns t

inductive Source (field : Bool) (src : Text) : Text → Prop where
  | parsed {a : Tags} : Prefix src → ISO.tags {} .date src = some a →
      Source field src (a.calendar.getD isoId)
  | bare : field = true → valueOK src = true → Source field src src

def Accepts (env : Host) (field : Bool) (src : Text) :=
  ∃ id, Source field src id ∧ env.has (id.map lowerASCII) = true

def viaISO (src : Text) :=
  plausible src && !ISO.rejected src &&
    match ISO.tags {} .date src with
    | none => true
    | some a => known ((a.calendar.getD isoId).map lowerASCII)

def mayResolve (field : Bool) (src : Text) :=
  viaISO src || (field && valueOK src && known (src.map lowerASCII))

theorem necessary {env : Host} {field : Bool} {src : Text} (ok : Accepts env field src) :
    mayResolve field src = true := by
  obtain ⟨id,path,present⟩ := ok
  have recognized := env.upper _ present
  rw [mayResolve,Bool.or_eq_true]
  cases path with
  | parsed pre got =>
    obtain ⟨begins,ns,t,parse⟩ := pre
    left
    rw [viaISO,begins,ISO.rejected,ISO.possible parse,got]
    exact recognized
  | bare yes grammar =>
    right
    rw [yes,grammar,recognized]; rfl

theorem denied {field : Bool} {src : Text} (no : mayResolve field src = false) (env : Host) :
    ¬ Accepts env field src := by
  intro ok
  rw [necessary ok] at no
  cases no

theorem no_reparse {env : Host} {s id : Text}
    (found : Source false s id) (absent : env.has (id.map lowerASCII) = false)
    (x : Text) (path : Source false s x) : env.has (x.map lowerASCII) = false := by
  cases found with
  | bare bad _ => cases bad
  | parsed _ first =>
    cases path with
    | bare bad _ => cases bad
    | parsed _ second =>
      rw [first] at second
      cases second
      exact absent

end JsProof.Objects.Temporal.CalendarId
