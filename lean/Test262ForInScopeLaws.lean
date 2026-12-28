import Test262ForInScopeProbes

/-!
For arbitrary outside values, closures from the head keep the
uninitialized binding, while declaration and statement functions see
the enumerated character. Without a local x all sites share the same
var, including closures captured before the assignment. The carried
theorem accepts any completed ordinary enumeration and both lexical
binding flavors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open ForOf.Lexical (Atom Site Place Probe Answer State Memory Closure collect globals temporary
  evaluate enter initializePattern statement shared lexical perform prepare)

theorem retained {outside place s} (ok : run (.localX outside place) = some s) :
    s.call .decl = some (.normal (str "i")) ∧
    s.call .body = some (.normal (str "i")) ∧
    s.call .current = some (.normal outside) := by
  rw [local_run] at ok
  cases ok
  exact ForOf.Lexical.lexical_split outside (str "i") place []

theorem expression_tdz {outside place s} (ok : run (.localX outside place) = some s)
    (included : place ≠ .absent) :
    s.call .expr = some .referenceError := by
  rw [local_run] at ok
  cases ok
  cases place with
  | absent => contradiction
  | beforeArray => exact (ForOf.Lexical.inside_tdz outside (str "i") []).2.2
  | insideArray => exact (ForOf.Lexical.inside_tdz outside (str "i") []).2.1

theorem empty_body {outside s} (ok : run (.bare outside) = some s) :
    s.call .before = some (.normal outside) ∧ s.call .expr = some .referenceError ∧
    s.memory.locals = [⟨str "i",false⟩] := by
  rw [ran] at ok
  cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem updated {x y direct s} (ok : run (.sharedX x y direct) = some s) (site : Site) :
    s.call site = some (.normal y) := by
  rw [shared_run] at ok
  cases ok
  exact ForOf.Lexical.shared_var x y direct [] site

theorem carried {keys : List Text} {u t : Store} {id : Nat}
    (walk : Objects.ForIn.Walk Objects.ForIn.still u (Objects.ForIn.start id) keys t)
    (old : ForOf.Lexical.Environment) (immutable : Bool) (h : Memory) :
    let xs := keys.map text
    let result := collect old immutable h xs
    ForOf.Lexical.invokeList result.1 result.2 = ForOf.Lexical.answers xs ∧
    Closure.invoke ⟨temporary old true,.probeType⟩ result.1 = some .referenceError ∧
    keys.Nodup ∧ ∀ i j, i < keys.length → j < keys.length → i ≠ j →
      ForOf.Lexical.site result.2 i ≠ ForOf.Lexical.site result.2 j := by
  dsimp only
  refine ⟨ForOf.Lexical.captured ..,ForOf.Lexical.head_retained ..,walk.once,?_⟩
  intro i j left right ne
  exact ForOf.Lexical.distinct (by rw [List.length_map]; exact left)
    (by rw [List.length_map]; exact right) ne _ _ _

theorem projection {scope : Form} {s} (ok : run scope = some s) :
    Objects.ForIn.Walk Objects.ForIn.still (single (source scope).1 (source scope).2.1)
      (Objects.ForIn.start 0) [(source scope).1] (single (source scope).1 (source scope).2.1) ∧
    ForOf.Sequence.Segments (source scope).1 (ForOf.Sequence.pieces (source scope).1) ∧
    s = visit (source scope).2.2 (source scope).1 scope := by
  refine ⟨?_,ForOf.Sequence.segmentation _,Option.some.inj (ok.symm.trans (ran scope))⟩
  have singleKey := sole (source scope).1 (source scope).2.1
  unfold singleton enumerate at singleKey
  cases h : Objects.ForIn.run Objects.ForIn.still 4
      (single (source scope).1 (source scope).2.1) (Objects.ForIn.start 0) with
  | none => rw [h] at singleKey; cases singleKey
  | some pair =>
    obtain ⟨ks,t⟩ := pair
    rw [h] at singleKey
    cases singleKey
    have walk := Objects.ForIn.sound h
    rw [walk.unchanged] at walk
    exact walk

end JsProof.Test262.ForInScope
