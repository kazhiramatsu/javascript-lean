import Test262ClassLabelsRead
import Test262Source

/-!
Script strictness does not change the class body's strict semantics or its label resolution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)


def approved : Program → Bool
  | .labels _ n s expected => tests n s expected
  | .order es qs => Order.accepts es qs

def Effects : Program → Prop
  | .labels phase n s expected => n ≤ 2^53 ∧ Ran phase n s expected
  | .order es qs => Order.Ordered es qs

theorem approved_iff {p} : approved p = true ↔ Effects p := by
  cases p with
  | order es qs => exact Order.order_iff
  | labels phase n s expected =>
    constructor
    · intro ok
      exact ⟨(of_decide_eq_true ok).1,labels phase ok⟩
    · rintro ⟨bound,done⟩
      exact decide_eq_true ⟨bound,done.checkedBreak,
        done.checkedContinue.trans (congrArg Prod.snd done.afterContinue),done.checkedText⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.ClassLabels
