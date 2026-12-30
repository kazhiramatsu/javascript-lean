import Test262ClassForwardArgsRead

/-!
Both input lists and both super calls are checked separately. One heap records the accesses, five counter writes and three receiver allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassForwardArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

open TargetSuper (fresh origin extendsFrom heritage build args Ran explicit explicit_done)
open FunctionNew (deny)
open CallTarget (Store)
open ClassCaptureArgs (OwnRead actual_length actual_index)

local instance (p : Program) : Decidable (Claims p) := by
  unfold Claims
  infer_instance

def approved (p : Program) :=
  matchesArgs p.initial p.base && matchesArgs p.sub.ownArgs p.sub.checked &&
    matchesArgs p.sub.forwarding p.base && matchesArgs p.sub2.ownArgs p.sub2.checked &&
    matchesArgs p.sub2.forwarding p.base && decide (Claims p)

theorem approved_iff {p} : approved p = true ↔ Effects p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,inspected_iff,inspected_iff,inspected_iff,inspected_iff,inspected_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨direct,first⟩,sent⟩,second⟩,last⟩,claims⟩
    obtain ⟨a,b,n,i,j⟩ := claims
    refine ⟨?_,heritage rfl,?_,heritage rfl,?_,?_,⟨a,b,n,i,j⟩,rfl,rfl⟩
    · exact constructed direct rfl rfl
        ⟨get_iff.mpr rfl,CountedLoop.exact_increment (by decide),set_iff.mpr rfl⟩ rfl
    · refine derived ⟨get_iff.mpr rfl,CountedLoop.exact_increment (by decide),set_iff.mpr rfl⟩
        first (constructed sent rfl rfl ?_ rfl) rfl ?_
      · exact ⟨get_iff.mpr rfl,CountedLoop.exact_increment (by decide),set_iff.mpr rfl⟩
      · rw [a];exact get_iff.mpr rfl
    · refine derived ⟨get_iff.mpr rfl,CountedLoop.exact_increment (by decide),set_iff.mpr rfl⟩
        second (constructed last rfl rfl ?_ rfl) rfl ?_
      · exact ⟨get_iff.mpr rfl,CountedLoop.exact_increment (by decide),set_iff.mpr rfl⟩
      · rw [b];exact get_iff.mpr rfl
    · rw [Access,n,i,j]
      exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  · intro effects
    exact ⟨⟨⟨⟨⟨effects.direct.input,effects.first.input⟩,effects.first.baseCall.input⟩,
      effects.second.input⟩,effects.second.baseCall.input⟩,effects.claims⟩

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

end JsProof.Test262.ClassForwardArgs
