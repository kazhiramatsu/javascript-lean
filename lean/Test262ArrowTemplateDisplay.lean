import Test262RegExpPatternSource
import Test262RegExpSourceRealm
import Test262ArrowBindings
import Test262NumberText
import Test262CompoundNumbers

/-!
EscapeRegExpPattern, ECMA-262 16th edition §22.2.6.13.1, steps 4–5.
The renderer is unconstrained outside the two queried source/flag pairs.
Changing either spelling preserves the complete parsed matcher.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

/-- A sufficient condition for the pattern display operation on this
fragment. Re-inserting the delimiters must form a valid lexical literal.
Recompiling it must construct exactly the same pattern matcher. -/
def Equivalent (p : Original) (shown : Text) : Prop :=
  ∃ name rule, literal name = some ⟨shown,p.flags⟩ ∧
    compile p.pattern p.flags = some rule ∧ compile shown p.flags = some rule

theorem equivalent_iff {p shown} :
    Equivalent p shown ↔
      (∃ name, literal name = some ⟨shown,p.flags⟩) ∧
      (compile p.pattern p.flags).isSome = true ∧
      compile shown p.flags = compile p.pattern p.flags := by
  constructor
  · rintro ⟨name,rule,source,origin,display⟩
    exact ⟨⟨name,source⟩,by rw [origin];rfl,display.trans origin.symm⟩
  · rintro ⟨⟨name,source⟩,valid,same⟩
    cases parsed : compile p.pattern p.flags with
    | none => rw [parsed] at valid; cases valid
    | some rule => exact ⟨name,rule,source,parsed,same.trans parsed⟩

theorem same_search {p shown} (equiv : Equivalent p shown) (subject : Text) (index : Number) :
    (compile p.pattern p.flags).map (fun r => r.search subject index) =
      (compile shown p.flags).map (fun r => r.search subject index) := by
  rw [(equivalent_iff.mp equiv).2.2]

theorem parsed_display {p shown} (equiv : Equivalent p shown) :
    ∃ name cs fs, literal name = some ⟨shown,p.flags⟩ ∧
      bytes name = '/' :: cs ++ '/' :: fs ∧ shown = cs.map Char.toNat ∧
      p.flags = fs.map Char.toNat := by
  obtain ⟨name,_,source,_⟩ := equiv
  obtain ⟨cs,fs,raw,content,flags⟩ := RegExpPatternSource.split_literal source
  exact ⟨_,_,_,source,raw,content,flags⟩

def close : Original := ⟨ascii "[)]",[]⟩
def arrow : Original := ⟨ascii "=>",[]⟩
def Allowed (render : Render) := Equivalent close (render close) ∧ Equivalent arrow (render arrow)

def plain : Render := fun p => p.pattern
def replaceClose (render : Render) : Render := fun p =>
  if p = close then ascii "[\\x29]" else render p
def replaceArrow (render : Render) : Render := fun p =>
  if p = arrow then ascii "[=]>" else render p

theorem literal_allowed : Allowed plain :=
  ⟨equivalent_iff.mpr ⟨⟨"/[)]/",rfl⟩,rfl,rfl⟩,
   equivalent_iff.mpr ⟨⟨"/=>/",rfl⟩,rfl,rfl⟩⟩

theorem close_allowed : Equivalent close (ascii "[\\x29]") :=
  equivalent_iff.mpr ⟨⟨"/[\\x29]/",rfl⟩,rfl,rfl⟩

theorem arrow_allowed : Equivalent arrow (ascii "[=]>") :=
  equivalent_iff.mpr ⟨⟨"/[=]>/",rfl⟩,rfl,rfl⟩

theorem replace_close (h : Allowed render) :
    Allowed (replaceClose render) ∧
    ∀ p, p ≠ close → replaceClose render p = render p := by
  have other : ∀ p, p ≠ close → replaceClose render p = render p := by
    intro p ne
    exact ite_eq_right ne
  refine ⟨⟨?_,?_⟩,other⟩
  · rw [replaceClose,ite_eq_left rfl]
    exact close_allowed
  · rw [other arrow (by decide)]
    exact h.2

theorem replace_arrow (h : Allowed render) :
    Allowed (replaceArrow render) ∧
    ∀ p, p ≠ arrow → replaceArrow render p = render p := by
  have other : ∀ p, p ≠ arrow → replaceArrow render p = render p := by
    intro p ne
    exact ite_eq_right ne
  refine ⟨⟨?_,?_⟩,other⟩
  · rw [other close (by decide)]
    exact h.1
  · rw [replaceArrow,ite_eq_left rfl]
    exact arrow_allowed

end JsProof.Test262.ArrowTemplate
