import Test262SmClassNamesAccess
import Test262ArrowTemplateGetter

/-!
An exact display of x selects the own setter. An equally valid singleton character class selects the poisoned prototype instead. Both displays recompile to the same matcher for every subject and starting index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

namespace Display
open Protected (target)
open Access (Entry getter setter session Built invoke)
open Objects.RegExpDisplay (Original Render)
open ArrowTemplate (Equivalent equivalent_iff Query readSource)

def atom : Original := ⟨ascii "x",[]⟩
def escape (r : Render) : Render :=
  fun p => if p = atom then ascii "[x]" else r p

theorem spelling :
    Equivalent atom (ascii "x") ∧ Equivalent atom (ascii "[x]") :=
  ⟨equivalent_iff.mpr ⟨⟨"/x/",rfl⟩,rfl,rfl⟩,
   equivalent_iff.mpr ⟨⟨"/[x]/",rfl⟩,rfl,rfl⟩⟩

theorem retained (r : Render) : escape r atom = ascii "[x]" ∧
    ∀ p, p ≠ atom → escape r p = r p :=
  ⟨ite_eq_left rfl,fun _ other => ite_eq_right other⟩

theorem source (r : Render) : ∃ f q, Query r atom ArrowTemplate.initial f q
    (r atom) ArrowTemplate.first :=
  ArrowTemplate.query rfl

def temporary := SmMethodYield.holder.put (key "b") (.fresh (num 4))
def temp := Protected.empty.setNode target temporary

theorem computed :
    SmMethodYield.Written Protected.empty target (key "b") (num 4) temp ∧
    Get Protected.trap temp target (key "b") (.object target) 3 (.normal (num 4),temp) ∧
    NumberText.render (.ofNat 4) = some (ascii "4") :=
  ⟨Objects.Properties.applyOne_iff.mp rfl,get_iff.mpr rfl,by decide +kernel⟩

def entries (title : String) :=
  [getter Access.keyA "hey" 1,getter (key "4") "4" 2,setter (key title) title 7 3]

def Ended (r : Render) (title : String) (thrown : V) :=
  let h := (session (entries title)).1
  let registry := (session (entries title)).2
  let hooks := invoke registry
  Equivalent atom (r atom) ∧ r atom = ascii title ∧
  Built Protected.empty [] (entries title) h registry ∧
  Get hooks h target Access.keyA (.object target) 3 (.normal (num 1),h) ∧
  Get hooks h target (key "4") (.object target) 3 (.normal (num 2),h) ∧
  Set hooks h target (key "x") (num 7) (.object target) 3 (.throwValue thrown,h)

theorem exact (r : Render) (shown : r atom = ascii "x") : Ended r "x" (num 3) :=
  ⟨shown.symm ▸ spelling.1,shown,Access.built_iff.mp rfl,get_iff.mpr rfl,
   get_iff.mpr rfl,set_iff.mpr rfl⟩

theorem counter (r : Render) : Ended (escape r) "[x]" (str "FAIL") ∧
    str "FAIL" ≠ num 3 := by
  have changed := (retained r).1
  exact ⟨⟨changed.symm ▸ spelling.2,changed,Access.built_iff.mp rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,set_iff.mpr rfl⟩,by decide⟩

theorem same_behavior (s : Text) (n : Values.Number) :
    (RegExpPatternSource.compile (ascii "x") []).map (fun k => k.search s n) =
      (RegExpPatternSource.compile (ascii "[x]") []).map (fun k => k.search s n) :=
  ArrowTemplate.same_search spelling.2 s n

end Display

end JsProof.Test262.SmClassNames
