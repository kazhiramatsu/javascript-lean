import Test262AsyncEvalParamsState

/-!
The async function rejects its capability with the declaration error. The async generator propagates the same error synchronously before any iterator can exist. A fresh-name control takes the normal branch, either fulfilling the empty function or creating a suspended-start generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
inductive Completion where
  | thrown
  | suspended
  | promise (rejected : Bool)
  deriving Repr, DecidableEq

structure Result where
  state : Store
  completion : Completion
  deriving Repr, DecidableEq

def failAt (generator : Bool) (state : Store) : Result :=
  let s := state.note .syntaxError
  if generator then ⟨s,.thrown⟩ else ⟨s.note (.settle true),.promise true⟩

def normalAt (generator : Bool) (state : Store) : Result :=
  if generator then ⟨state.note .createIterator,.suspended⟩
  else ⟨(state.note .startBody).note (.settle false),.promise false⟩

def Function.invoke (f : Function) (old : Global) (decl : Inner.Declaration) : Option Result :=
  let entered := f.begin old decl.name
  match instantiate f decl.name with
  | .syntaxError => some (failAt f.generator entered)
  | .caller => some (normalAt f.generator (entered.declare decl))
  | .isolated => none

def Function.run (f : Function) (old : Global) : Option Result := do
  f.invoke old (← Inner.parse f.text)

theorem no_parse {f : Function} (h : Inner.parse f.text = none) (old : Global) :
    f.run old = none := by rw [Function.run,h]; rfl

theorem activated {f : Function} {old : Global} {r : Result} (h : f.run old = some r) :
    ∃ decl, Inner.Parsed f.text decl ∧ f.invoke old decl = some r := by
  obtain ⟨d,ok,activation⟩ := AsyncEdge.bind_some h
  exact ⟨d,Inner.parsed ok,activation⟩

theorem blocked (f : Function) (old : Global) (decl : Inner.Declaration)
    (clash : ScopeEval.Clash decl.name.spelling f.interval) :
    f.invoke old decl = some (failAt f.generator (f.begin old decl.name)) := by
  rw [Function.invoke,(conflict_iff f decl.name).mpr clash]

theorem failed_at_arguments (f : Function) (old : Global) (rhs : Option Text) :
    f.invoke old ⟨.arguments,rhs⟩ = some (failAt f.generator (f.begin old .arguments)) := by
  exact blocked _ _ _ ((conflict_iff f .arguments).mp (argument_conflict f))

theorem initializer_skipped (f : Function) (old : Global) (value : Text) :
    f.invoke old ⟨.arguments,some value⟩ = f.invoke old ⟨.arguments,none⟩ := by
  rw [failed_at_arguments,failed_at_arguments]

theorem unblocked (f : Function) (old : Global) (rhs : Option Text) :
    f.invoke old ⟨.localVar,rhs⟩ = some (normalAt f.generator
      ((f.begin old .localVar).declare ⟨.localVar,rhs⟩)) := by
  rw [Function.invoke]
  dsimp only
  rw [fresh_name]

theorem unchanged_global {f : Function} {old : Global} {decl : Inner.Declaration} {r : Result}
    (ok : f.invoke old decl = some r) : r.state.global = old := by
  rw [Function.invoke] at ok
  dsimp only at ok
  cases place : instantiate f decl.name with
  | isolated => rw [place] at ok; cases ok
  | syntaxError =>
    rw [place] at ok
    cases ok
    unfold failAt
    cases f.generator <;> rfl
  | caller =>
    rw [place] at ok
    cases ok
    unfold normalAt
    cases f.generator <;> exact (declare_local _ _).1

end JsProof.Test262.AsyncEvalParams
