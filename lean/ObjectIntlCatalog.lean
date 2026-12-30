import ObjectIntlNumeral
import ObjectIntlCanonicalList

/-!
ECMA-402 (2026), Tables 2 and 30. The inventory of supported
names may vary by implementation. The complete sanctioned-unit list
and the mandatory simple numbering-system keys are independent of
the JS helper under observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Options (ascii)

inductive Kind where
  | calendars | collations | currencies | numerals | zones | units
  deriving DecidableEq, Repr, Lean.ToExpr

def Kind.name : Kind → String
  | .calendars => "calendar"
  | .collations => "collation"
  | .currencies => "currency"
  | .numerals => "numberingSystem"
  | .zones => "timeZone"
  | .units => "unit"

def Kind.array : Kind → String
  | .currencies => "currencies"
  | k => k.name ++ "s"

def parseKind : Text → Option Kind
  | xs => [Kind.calendars,.collations,.currencies,.numerals,.zones,.units].find?
      (fun k => decide (xs = ascii k.name))

def simple := ["acre","bit","byte","celsius","centimeter","day","degree",
    "fahrenheit","fluid-ounce","foot","gallon","gigabit","gigabyte","gram",
    "hectare","hour","inch","kilobit","kilobyte","kilogram","kilometer",
    "liter","megabit","megabyte","meter","microsecond","mile","mile-scandinavian",
    "milliliter","millimeter","millisecond","minute","month","nanosecond","ounce",
    "percent","petabyte","pound","second","stone","terabit","terabyte",
    "week","yard","year"].map ascii

def digits := ["adlm","ahom","arab","arabext","bali","beng","bhks",
    "brah","cakm","cham","deva","diak","fullwide","gara",
    "gong","gonm","gujr","gukh","guru","hanidec","hmng",
    "hmnp","java","kali","kawi","khmr","knda","krai",
    "lana","lanatham","laoo","latn","lepc","limb","mathbold",
    "mathdbl","mathmono","mathsanb","mathsans","mlym","modi","mong",
    "mroo","mtei","mymr","mymrepka","mymrpao","mymrshan","mymrtlng",
    "nagm","newa","nkoo","olck","onao","orya","osma",
    "outlined","rohg","saur","segment","shrd","sind","sinh",
    "sora","sund","sunu","takr","talu","tamldec","telu",
    "thai","tibt","tirh","tnsa","tols","vaii","wara",
    "wcho"].map ascii

def upper (c : Nat) := decide (65 ≤ c ∧ c ≤ 90)
def currency (code : Text) := decide (code.length = 3) && code.all upper

def supported (x : Text) (xs : List Text) := Canonical.admitted x xs

theorem supported_iff {x xs} : supported x xs = true ↔ x ∈ xs := Canonical.admits_iff

def inType (x : Text) := LocaleOptions.inType x && decide (x.map Language.lower = x)

def wellFormed (k : Kind) (x : Text) :=
  match k with
  | .currencies => currency x
  | .units => supported x simple
  | .zones => !x.isEmpty
  | _ => inType x

structure Published (k : Kind) (xs : List Text) : Prop where
  nonempty : xs ≠ []
  valid : ∀ x ∈ xs, wellFormed k x = true
  lengths : xs.length ≤ 4294967295
  sanctioned : k = .units → ∀ x ∈ simple, x ∈ xs
  required : k = .numerals → ∀ x ∈ digits, x ∈ xs

/-- Data for keys resolved via Unicode locale extensions ca or nu.
For this specialization the English service has the advertised
membership. The selected default may vary, subject to membership.
DurationFormat needs this alignment as an extra assumption. -/
structure OptionsData (xs : List Text) where
  catalog : Numeral.Catalog
  matchesList : ∀ x, catalog.supports x = supported x xs

def picked (d : OptionsData xs) (name : Text) :=
  (Numeral.resolve d.catalog ⟨ascii "en",none,some name⟩).system

theorem picked_iff (d : OptionsData xs) (x : Text) :
    picked d x = x ↔ x ∈ xs := by
  unfold picked
  rw [Numeral.option_iff,d.matchesList,supported_iff]

end JsProof.Objects.Intl.Catalogue
