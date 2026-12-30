import Test262AnnexEscapeCall
import Test262GeneratorMetaProbe
import Test262GlobalConstructorNew
import Test262GlobalConstructorProbe

/-!
The Annex B globals have the same ordinary hidden data binding. The pinned helpers probe writes, deletion, and rejection of a non-constructor as newTarget before collecting the empty argument list. Direct new evaluates the empty string argument before failing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeSurface
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open AnnexEscape (Native Signature signature initial binding global deny)

/-- Trial assignment, exact restore and final deletion by verifyProperty. -/
def after (k : Native) : GeneratorMeta.World :=
  {initial k with heap := ⟨[{},fn 0 "" 0,{prototype := some 0},fn 1 k.name 1,
    fn 1 "TypeError" 1 [hidden "prototype" (.object 5) false false],
    {prototype := some 0},{prototype := some 5}],()⟩}

structure Checks (k : Native) : Prop where
  dot : Get deny (initial k).heap 2 (key k.name) (.object 2) 1
    (.normal (.object 3),(initial k).heap)
  bracket : Get deny (initial k).heap 2 (key k.name) (.object 2) 1
    (.normal (.object 3),(initial k).heap)
  function : ((initial k).role 3).callable = true
  hidden : ¬ Properties.Enumerates (initial k).heap 2 (key k.name)
  restored : GeneratorMeta.writeCheck (initial k).heap 2 (key k.name) (.object 3) true =
    some (initial k).heap
  helper : GeneratorMeta.Probe.run (initial k) 2 (key k.name)
    (.descriptor none true false true) = some (binding,after k)
  gone : Search (after k).heap 2 (key k.name) 2 none

theorem checks (k : Native) : Checks k := by
  have h := signature k
  refine ⟨h.get,h.get,h.callable,GeneratorMeta.hidden_own (o := global k)
    (v := .object 3) (w := true) (c := true) rfl ?_,?_,?_,search_iff.mpr ?_⟩ <;>
    cases k <;> rfl

structure Rejects (k : Native) : Prop where
  typeof : ((initial k).role 3).callable = true
  direct : ∀ n, GlobalConstructor.EvaluateNew .functionOnly .text n .typeError n
  typeError : (initial k).instanceTest (.object 6) 4 = some true
  reflected : GlobalConstructor.probe ((initial k).role 3).constructible =
    some (.typeError,GlobalConstructor.initial false)
  helper : GlobalConstructor.helper ((initial k).role 3).constructible = some false

theorem rejects (k : Native) : Rejects k := by
  have h := signature k
  refine ⟨h.callable,fun n => .rejects (GlobalConstructor.values .text n) rfl,?_,?_,?_⟩
  · cases k <;> rfl
  · rw [h.constructible]
    exact GlobalConstructor.invalid _
  · rw [GlobalConstructor.reflects,h.constructible]

end JsProof.Test262.AnnexEscapeSurface
