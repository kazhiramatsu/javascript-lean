import Test262ClassicForLabelRead

/-!
Each accepted Script has a full sequence of outer executions.
Its inner loop results have executions for all possible entry states,
including an explicit equivalence of local named and bare targets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

def NestedSound (j : Job) : Prop :=
  match j.layout with
  | .single => True
  | .pairs target =>
      (∀ s, ∃ n r, n ≤ s.i+2 ∧
          Execution (inner j.how j.cut target).machine ["nested"] n s r ∧
          row j.how j.cut target s = (discharge (some "nested") r.exit,r.state) ∧
          r.state.i = s.i) ∧
      ∀ s, perform j.how j.cut j.limit (.pairs .nearest) s =
             perform j.how j.cut j.limit (.pairs .nested) s

theorem nested_sound (j : Job) : NestedSound j := by
  unfold NestedSound
  cases j.layout with
  | single => exact trivial
  | pairs target => exact ⟨row_execution _ _ _,same_local _ _ _⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p ∧
    ∀ j ∈ p.first::p.rest, NestedSound j

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok,
    fun job _ => nested_sound job⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result,_⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.ClassicForLabel
