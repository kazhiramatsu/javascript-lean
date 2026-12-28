import Test262TemplateSteps
import Test262ArrowTemplate

/-!
ES2025 §22.2.6.13.1 constrains observable matcher behavior. It permits
multiple source spellings. These witnesses compile to identical rules.
The interpolation concatenates two primitive strings after ordinary Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateDisplay
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open Objects.RegExpDisplay (Render Original)
open ArrowTemplate (Equivalent equivalent_iff plain readSource Query initial first second)
open StringScripts (World)
open TemplateSteps

def left : Original := ⟨ascii "a",[]⟩
def right : Original := ⟨ascii "b",[]⟩

def text (r : Render) := r left ++ r right

def Admitted (r : Render) :=
  Equivalent left (r left) ∧ Equivalent right (r right) ∧ Text.Representable (text r)

def alternate (p : Original) (s : Text) (r : Render) : Render := fun x =>
  if x = p then s else r x

def leftOther := alternate left (ascii "\\x61") plain
def rightOther := alternate right (ascii "\\x62") plain

theorem plain_left : Equivalent left (ascii "a") :=
  equivalent_iff.mpr ⟨⟨"/a/",rfl⟩,rfl,rfl⟩

theorem plain_right : Equivalent right (ascii "b") :=
  equivalent_iff.mpr ⟨⟨"/b/",rfl⟩,rfl,rfl⟩

theorem escaped_left : Equivalent left (ascii "\\x61") :=
  equivalent_iff.mpr ⟨⟨"/\\x61/",rfl⟩,rfl,rfl⟩

theorem escaped_right : Equivalent right (ascii "\\x62") :=
  equivalent_iff.mpr ⟨⟨"/\\x62/",rfl⟩,rfl,rfl⟩

theorem plain_valid : Admitted plain :=
  ⟨plain_left,plain_right,Strings.allowed_iff.mp rfl⟩

theorem escaped_first : Admitted leftOther ∧ text leftOther = ascii "\\x61b" :=
  ⟨⟨escaped_left,plain_right,Strings.allowed_iff.mp rfl⟩,rfl⟩

theorem escaped_second : Admitted rightOther ∧ text rightOther = ascii "a\\x62" :=
  ⟨⟨plain_left,escaped_right,Strings.allowed_iff.mp rfl⟩,rfl⟩

theorem other_inputs (ne : x ≠ p) : alternate p s r x = r x := ite_eq_right ne

def observe (r : Render) (h : World) : Option (Text × World) := do
  let (a,t) ← readSource r left h
  let (b,u) ← readSource r right t
  let value := a ++ b
  guard (Strings.allowed value)
  pure (value,u)

theorem observation (ok : Admitted r) :
    observe r initial = some (text r,second) := by
  have a : readSource r left initial = some (r left,first) := rfl
  have b : readSource r right first = some (r right,second) := rfl
  exact repack a (repack b (repack (permit (Strings.allowed_iff.mpr ok.2.2)) rfl))

theorem getters (r : Render) :
    ∃ a p b q, Query r left initial a p (r left) first ∧
      Query r right first b q (r right) second ∧ a.id ≠ b.id := by
  have one : readSource r left initial = some (r left,first) := rfl
  have two : readSource r right first = some (r right,second) := rfl
  obtain ⟨a,p,h⟩ := ArrowTemplate.query one
  obtain ⟨b,q,t⟩ := ArrowTemplate.query two
  refine ⟨a,p,b,q,h,t,?_⟩
  intro same
  have found := h.evaluated.made.object
  rw [same,t.evaluated.made.fresh] at found
  cases found

end JsProof.Test262.TemplateDisplay
