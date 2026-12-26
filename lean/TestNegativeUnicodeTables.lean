import TestNegativeRegExp

/-!
Names for Unicode-aware property escapes, ECMA-262 (2025) §§22.2.1.1, 22.2.2.9,
tables 69–71, and the gc rows of Unicode 16.0 PropertyValueAliases.txt.
Exact spellings are required. The Script and Script_Extensions values are
deliberately over-approximated by the lexical grammar. These finite tables
identify names only. No regular expression engine or character database is
called when checking a proof.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.UnicodeSets

def scriptNames : List String := ["Script", "sc", "Script_Extensions", "scx"]
def categoryNames : List String := ["General_Category", "gc"]

def binary : List String :=
  ["AHex", "ASCII", "ASCII_Hex_Digit", "Alpha", "Alphabetic", "Any", "Assigned",
   "Bidi_C", "Bidi_Control", "Bidi_M", "Bidi_Mirrored", "CI", "CWCF", "CWCM",
   "CWKCF", "CWL", "CWT", "CWU", "Case_Ignorable", "Cased",
   "Changes_When_Casefolded", "Changes_When_Casemapped", "Changes_When_Lowercased",
   "Changes_When_NFKC_Casefolded", "Changes_When_Titlecased",
   "Changes_When_Uppercased", "DI", "Dash", "Default_Ignorable_Code_Point", "Dep",
   "Deprecated", "Dia", "Diacritic", "EBase", "EComp", "EMod", "EPres", "Emoji",
   "Emoji_Component", "Emoji_Modifier", "Emoji_Modifier_Base", "Emoji_Presentation",
   "Ext", "ExtPict", "Extended_Pictographic", "Extender", "Gr_Base", "Gr_Ext",
   "Grapheme_Base", "Grapheme_Extend", "Hex", "Hex_Digit", "IDC", "IDS", "IDSB",
   "IDST", "IDS_Binary_Operator", "IDS_Trinary_Operator", "ID_Continue", "ID_Start",
   "Ideo", "Ideographic", "Join_C", "Join_Control", "LOE", "Logical_Order_Exception",
   "Lower", "Lowercase", "Math", "NChar", "Noncharacter_Code_Point", "Pat_Syn",
   "Pat_WS", "Pattern_Syntax", "Pattern_White_Space", "QMark", "Quotation_Mark",
   "RI", "Radical", "Regional_Indicator", "SD", "STerm", "Sentence_Terminal",
   "Soft_Dotted", "Term", "Terminal_Punctuation", "UIdeo", "Unified_Ideograph",
   "Upper", "Uppercase", "VS", "Variation_Selector", "White_Space", "XIDC", "XIDS",
   "XID_Continue", "XID_Start", "space"]

def categories : List String :=
  ["C", "Cased_Letter", "Cc", "Cf", "Close_Punctuation", "Cn", "Co", "Combining_Mark",
   "Connector_Punctuation", "Control", "Cs", "Currency_Symbol", "Dash_Punctuation",
   "Decimal_Number", "Enclosing_Mark", "Final_Punctuation", "Format",
   "Initial_Punctuation", "L", "LC", "Letter", "Letter_Number", "Line_Separator",
   "Ll", "Lm", "Lo", "Lowercase_Letter", "Lt", "Lu", "M", "Mark", "Math_Symbol",
   "Mc", "Me", "Mn", "Modifier_Letter", "Modifier_Symbol", "N", "Nd", "Nl", "No",
   "Nonspacing_Mark", "Number", "Open_Punctuation", "Other", "Other_Letter",
   "Other_Number", "Other_Punctuation", "Other_Symbol", "P", "Paragraph_Separator",
   "Pc", "Pd", "Pe", "Pf", "Pi", "Po", "Private_Use", "Ps", "Punctuation", "S", "Sc",
   "Separator", "Sk", "Sm", "So", "Space_Separator", "Spacing_Mark", "Surrogate",
   "Symbol", "Titlecase_Letter", "Unassigned", "Uppercase_Letter", "Z", "Zl", "Zp",
   "Zs", "cntrl", "digit", "punct"]

def strings : List String :=
  ["Basic_Emoji", "Emoji_Keycap_Sequence", "RGI_Emoji", "RGI_Emoji_Flag_Sequence",
   "RGI_Emoji_Modifier_Sequence", "RGI_Emoji_Tag_Sequence", "RGI_Emoji_ZWJ_Sequence"]

def has (name : String) : List String → Bool
  | [] => false
  | x :: xs => if name = x then true else has name xs

theorem has_iff {name names} : has name names = true ↔ name ∈ names := by
  induction names with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons x xs ih =>
    rw [has]
    by_cases same : name = x
    · cases same
      rw [ite_eq_left rfl]
      exact ⟨fun _ => .head _, fun _ => rfl⟩
    · rw [ite_eq_right same]
      constructor
      · intro found; exact .tail _ (ih.mp found)
      · intro mem
        cases mem with
        | head => exact False.elim (same rfl)
        | tail _ rest => exact ih.mpr rest

def valueChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
    ('0' ≤ c && c ≤ '9') || decide (c = '_')

inductive Property where
  | lone (value : String)
  | pair (name : String) (value : List Char)
  deriving Repr

structure Site where
  sets : Bool
  upper : Bool
  complement : Bool
  deriving Repr

inductive Allowed (site : Site) : Property → Prop where
  | category : w ∈ categories → Allowed site (.lone w)
  | binaryName : w ∈ binary → Allowed site (.lone w)
  | sequence : w ∈ strings → site.sets = true → site.upper = false →
      site.complement = false → Allowed site (.lone w)
  | gc : name ∈ categoryNames → String.ofList val ∈ categories →
      Allowed site (.pair name val)
  | script : name ∈ scriptNames → val ≠ [] → val.all valueChar = true →
      Allowed site (.pair name val)

def allowed (site : Site) : Property → Bool
  | .lone w => has w categories || has w binary ||
      (has w strings && site.sets && !site.upper && !site.complement)
  | .pair name val =>
    (has name categoryNames && has (String.ofList val) categories) ||
    (has name scriptNames && !(val.isEmpty) && val.all valueChar)

private theorem nonempty_iff {xs : List α} : (!xs.isEmpty) = true ↔ xs ≠ [] := by
  cases xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => False.elim (h rfl)⟩
  | cons _ _ => exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩

private theorem no_iff {b : Bool} : (!b) = true ↔ b = false := by
  cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem allowed_iff {site p} : allowed site p = true ↔ Allowed site p := by
  cases p with
  | lone w =>
    rw [allowed, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, no_iff, no_iff, has_iff, has_iff, has_iff]
    constructor
    · rintro ((a | b) | ⟨⟨⟨c, mode⟩, upper⟩, complement⟩)
      · exact .category a
      · exact .binaryName b
      · exact .sequence c mode upper complement
    · intro ok
      cases ok with
      | category a => exact Or.inl (Or.inl a)
      | binaryName b => exact Or.inl (Or.inr b)
      | sequence c mode upper complement => exact Or.inr ⟨⟨⟨c, mode⟩, upper⟩, complement⟩
  | pair name val =>
    rw [allowed, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      has_iff, has_iff, has_iff, nonempty_iff]
    constructor
    · rintro (⟨name, value⟩ | ⟨⟨name, nonempty⟩, chars⟩)
      · exact .gc name value
      · exact .script name nonempty chars
    · intro ok
      cases ok with
      | gc a b => exact Or.inl ⟨a, b⟩
      | script a b c => exact Or.inr ⟨⟨a, b⟩, c⟩

/-- Explicit values can only be attached to non-binary properties. -/
theorem nonbinary {site name val} (ok : Allowed site (.pair name val)) :
    name ∈ categoryNames ∨ name ∈ scriptNames := by
  cases ok with
  | gc present _ => exact Or.inl present
  | script present _ _ => exact Or.inr present

/-- Outside the character properties, only a positive, non-complemented
    escape in Unicode Sets mode can be admitted. -/
theorem string_site {site w} (ok : Allowed site (.lone w))
    (notGc : w ∉ categories) (notBinary : w ∉ binary) :
    w ∈ strings ∧ site.sets = true ∧ site.upper = false ∧ site.complement = false := by
  cases ok with
  | category present => exact False.elim (notGc present)
  | binaryName present => exact False.elim (notBinary present)
  | sequence a b c d => exact ⟨a, b, c, d⟩

end JsProof.Test262.Negative.UnicodeSets
