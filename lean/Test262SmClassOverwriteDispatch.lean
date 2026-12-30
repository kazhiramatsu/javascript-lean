import Test262SmClassOverwriteStep

/-!
Data reads do not call overwritten accessors. Getter reads preserve the original receiver, and a dynamic function produced by the getter is allocated before its call changes result. An invoked throwing member cannot satisfy the successful trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


theorem data {h : World} {x r p o k f}
    (receiver : h.node x = some r) (miss : r.own k = none) (parent : r.prototype = some p)
    (owner : h.node p = some o) (method : o.own k = some (ClassDefinition.method f)) :
    Get call h x k (.object x) 2 (.normal (.object f),h) :=
  ⟨_,.parent receiver miss parent (.own owner method),.data⟩

theorem accessor {h : World} {x r p o k f s}
    (receiver : h.node x = some r) (miss : r.own k = none) (parent : r.prototype = some p)
    (owner : h.node p = some o) (getter : o.own k = some (.accessor (some f) s false true)) :
    Get call h x k (.object x) 2 (call f (.object x) [] h) :=
  ⟨_,.parent receiver miss parent (.own owner getter),.getter⟩

theorem returns_function {h : World} {x r p o f s text n q}
    (receiver : h.node x = some r) (miss : r.own (target q) = none) (parent : r.prototype = some p)
    (owner : h.node p = some o)
    (getter : o.own (target q) = some (.accessor (some f) s false true))
    (found : find h f = some ⟨f,some p,.factory text n⟩)
    (source : Dynamic text n) (invoke : q.call = true) :
    ∃ j t, h.node j = none ∧
      Get call h x (target q) (.object x) 2 (.normal (.object j),t) ∧
      t.extra.result = h.extra.result ∧ Applied q t x (.object j) (add t n) ∧
      (add t n).extra.result = h.extra.result+n := by
  have access := accessor receiver miss parent owner getter
  have fact := compiled h source
  have produced : call f (.object x) [] h = eval h (.factory text n) := called found
  rw [produced,fact.1] at access
  exact ⟨_,_,fact.2.1,access,fact.2.2.2.1,.invoke invoke (fact.2.2.2.2 x),rfl⟩

theorem throws {q h x f p s t}
    (found : find h f = some ⟨f,p,.raise s⟩) (invoke : q.call = true) :
    ¬ Applied q h x (.object f) t := by
  intro hit
  cases hit with
  | read no => exact Bool.noConfusion (invoke.symm.trans no)
  | invoke _ ok => rw [raises found] at ok;cases ok

end JsProof.Test262.SmClassOverwrite
