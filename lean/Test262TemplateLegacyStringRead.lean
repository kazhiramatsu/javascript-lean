import Test262TemplateValuesSection
import Test262StringLegacyRead

/-! A single quoted numeric escape inside one template substitution.
Read the two template sections using the regular template grammar.
Only the quoted StringLiteral can use a legacy escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemplateLegacyString
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)
open Objects (Heap)
open StringLegacy (Digits ReadDigits decode decode_iff Decoded)
open TemplateValues (Segment Section sectionText section_iff)
abbrev Input := List Char

structure Program where
  first : Segment
  digits : Digits
  last : Segment
  expected : Text
  deriving Lean.ToExpr

def stem := bytes "assert.sameValue(\u0060"
def hole := bytes "'\\"
def close := bytes ");"

def read (s : String) : Option Program := do
  let cs ← StringLegacy.skip stem ((bytes s).dropWhile whitespace)
  let (a,kind,t) ← sectionText cs
  guard (kind = .hole)
  let d ← StringLegacy.skip hole t
  let (digits,v) ← StringLegacy.readDigits d
  let more ← StringLegacy.skip ['}'] v
  let (b,e,r) ← sectionText more
  guard (e = .final)
  let (rhs,tail) ← StringLegacy.literal r
  let endOfFile ← StringLegacy.skip close tail
  guard (endOfFile.all whitespace)
  return ⟨a,digits,b,rhs⟩

def Parsed (s : String) (p : Program) :=
  ∃ cs t d v more r tail rest,
    (bytes s).dropWhile whitespace = stem ++ cs ∧ Section cs p.first .hole t ∧
    t = hole ++ d ∧ ReadDigits d p.digits v ∧ v = '}'::more ∧
    Section more p.last .final r ∧
    StringLegacy.literal r = some (p.expected,tail) ∧ tail = close ++ rest ∧
    rest.all whitespace = true

theorem read_iff {s p} : read s = some p ↔ Parsed s p := by
  constructor
  · intro ok
    obtain ⟨cs,beginning,ok⟩ := unpack ok
    obtain ⟨⟨a,kind,t⟩,first,ok⟩ := unpack ok
    obtain ⟨_,mid,ok⟩ := unpack ok
    obtain ⟨d,start,ok⟩ := unpack ok
    obtain ⟨⟨digits,v⟩,spell,ok⟩ := unpack ok
    obtain ⟨more,ending,ok⟩ := unpack ok
    obtain ⟨⟨b,e,r⟩,last,ok⟩ := unpack ok
    obtain ⟨_,stop,ok⟩ := unpack ok
    obtain ⟨⟨rhs,tail⟩,value,ok⟩ := unpack ok
    obtain ⟨rest,final,ok⟩ := unpack ok
    obtain ⟨_,space,ok⟩ := unpack ok
    cases ok
    have eq := allowed mid
    have endOfTemplate := allowed stop
    cases eq
    cases endOfTemplate
    exact ⟨cs,t,d,v,more,r,tail,rest,StringLegacy.skip_iff.mp beginning,
      section_iff.mp first,StringLegacy.skip_iff.mp start,StringLegacy.readDigits_iff.mp spell,
      StringLegacy.skip_iff.mp ending,section_iff.mp last,value,
      StringLegacy.skip_iff.mp final,allowed space⟩
  · rintro ⟨cs,t,d,v,more,r,tail,rest,beginning,first,start,spell,ending,last,value,final,space⟩
    exact repack (StringLegacy.skip_iff.mpr beginning)
      (repack (section_iff.mpr first) (repack (permit (by rfl))
      (repack (StringLegacy.skip_iff.mpr start) (repack (StringLegacy.readDigits_iff.mpr spell)
      (repack ((StringLegacy.skip_iff (wanted := ['}']) (tail := more)).mpr ending)
      (repack (section_iff.mpr last) (repack (permit (by rfl))
      (repack value (repack (StringLegacy.skip_iff.mpr final) (repack (permit space) rfl))))))))))

end JsProof.Test262.TemplateLegacyString
