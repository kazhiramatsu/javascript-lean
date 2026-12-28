import Test262ForInHeadTarget

/-!
Two enumerations use the same null-prototype holder. Between
them only the disjoint array-prototype projection is modified. The
head's second reference denotes index 1 of a fresh one-element array
whose first element is the earlier binding's value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Values (Text)
open ForOf.Lexical (Atom Memory Answer globals load num destructured readVar)
open GeneratorMeta (ascii str)
open Objects.ForIn (run still start Walk)
open ForInScope (text)

def firstPass (current : GeneratorMeta.Store) : Option (Atom × GeneratorMeta.Store) := do
  let ([k],t) ← run still 3 current (start 0) | none
  let .normal v ← outer [text k] | none
  pure (v,t)

def secondPass (first : Atom) (current : GeneratorMeta.Store) (s : State) :
    Option (State × GeneratorMeta.Store) := do
  let ([k],t) ← run still 3 current (start 0) | none
  let final ← put first (text k) s
  pure (final.extra,t)

def dual (s : State) : Option (Atom × State × GeneratorMeta.Store) := do
  let (x,h) ← firstPass (← prepared)
  let (t,after) ← secondPass x h s
  pure (x,t,after)

def holder : GeneratorMeta.Store :=
  ⟨[({} : Objects.Object).put (GeneratorMeta.key "key") (.fresh (num 1))],()⟩

theorem both_walks :
    prepared = some holder ∧
    Walk still holder (start 0) [ascii "key"] holder ∧
    firstPass holder = some (str "key",holder) :=
  ⟨rfl,Objects.ForIn.run_iff.mp ⟨3,rfl⟩,rfl⟩

theorem dual_exact (s : State) :
    dual s = some (str "key",sent s (str "key"),holder) := by
  have second : secondPass (str "key") holder s = some (sent s (str "key"),holder) :=
    by
      change (put (str "key") (str "key") s).bind (fun h => some (h.extra,holder)) = _
      rw [put_exact]
      rfl
  change (secondPass (str "key") holder s).bind (fun answer =>
      some (str "key",answer.1,answer.2)) = _
  rw [second]
  rfl

def results : Option (List Answer) := do
  let (first,s,_) ← dual {}
  pure [.normal first,.normal s.value]

theorem captured : results = some [.normal (str "key"),.normal (str "key")] :=
  by rw [results,dual_exact]; rfl

end JsProof.Test262.ForInHead
