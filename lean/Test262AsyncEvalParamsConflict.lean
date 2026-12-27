import Test262AsyncEvalParamsScope
import Test262AsyncEvalParamsInner

/-!
EvalDeclarationInstantiation visits the fresh eval lexical record and the parameter frame and stops before the callee variable record. A binding need not be initialized to block a declaration. Both the ordinary default name p and arguments conflict. The fresh local control demonstrates the non-throwing branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def instantiate (f : Function) (name : Inner.Name) : ScopeEval.Place :=
  ScopeEval.instantiate false f.interval name.spelling

theorem instantiated (f : Function) (name : Inner.Name) :
    ScopeEval.Instantiated false f.interval name.spelling (instantiate f name) :=
  ScopeEval.instantiated ..

theorem conflict_iff (f : Function) (name : Inner.Name) :
    instantiate f name = .syntaxError ↔ ScopeEval.Clash name.spelling f.interval := by
  rw [instantiate,ScopeEval.instantiate]
  have eq : ScopeEval.clashes name.spelling f.interval = true ↔
      ScopeEval.Clash name.spelling f.interval := ScopeEval.clash_iff
  rw [← eq]
  cases ScopeEval.clashes name.spelling f.interval <;> decide

theorem argument_conflict (f : Function) : instantiate f .arguments = .syntaxError :=
  (conflict_iff _ _).mpr (.outer (.here (present f)))

theorem parameter_conflict (f : Function) : instantiate f .parameter = .syntaxError := by
  rcases f with ⟨_,_,pos,_,_⟩
  cases pos <;> rfl

theorem fresh_name (f : Function) : instantiate f .localVar = .caller := by
  rcases f with ⟨_,_,pos,_,_⟩
  cases pos <;> rfl

theorem classification (f : Function) (name : Inner.Name) :
    instantiate f name = if name == .localVar then .caller else .syntaxError := by
  cases name with
  | arguments => exact argument_conflict f
  | parameter => exact parameter_conflict f
  | localVar => exact fresh_name f

theorem failure_before_read (f : Function) (later : f.position = .after) :
    lookup "arguments" f.frame = some .uninitialized ∧
    instantiate f .arguments = .syntaxError := by
  refine ⟨?_,argument_conflict f⟩
  rw [(origin f).1,later]; rfl

end JsProof.Test262.AsyncEvalParams
