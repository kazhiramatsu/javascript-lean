import Test262ModuleNamespaceIntegrity

/-!
Finite enumeration and the exact number of checked assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

def initializeCollection (s : World) (owner x : String) (items : List String) : Option World := do
  let loc : Location := ⟨owner,x⟩
  let env ← initializeValue s.locals loc undef
  return {s with locals := env, saved := (loc,.keys (items.map Key.name)) :: s.saved}

def collection (s : World) (owner x : String) : Option (List Key) := do
  let .ok (.keys xs) ← localValue s owner x | none
  return xs

def resolveKeys (s : World) (owner : String) : Sequence → Option (List Key)
  | .inlineKeys xs => xs.mapM (keyValue s owner)
  | .saved x => collection s owner x
  | .spread x ys => do
    let items ← collection s owner x
    return items ++ (← ys.mapM (keyValue s owner))

def judge (s : World) (owner : String) (expectation : Expect) (out : Outcome Item) : Option Bool := do
  match expectation,out with
  | .raised expected,.error actual => return expected == actual
  | .raised _,.ok _ => return false
  | .completion d,.ok (.plain v) => return V.same v (.scalar d)
  | .identity name,.ok (.plain v) =>
    let .ok (.plain other) ← localValue s owner name | none
    return V.same v other
  | _,_ => none

def compareKey (db : Modules.Table) (s : World) (owner : String) (key : Key) :
    Iteration → Option Bool
  | .define p throwing c expectation => do
    let m ← target db s owner p
    judge s owner expectation (← access db s m key (.define throwing c))
  | .writable p expected => do
    let m ← target db s owner p
    let .ok (some d) ← own db s.locals m key | none
    return d.writable == expected

-- No abrupt result is converted into a false assertion unless the
-- original observation explicitly expects an exception.
def every {α} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | x::xs => do
    if ← f x then every f xs else return false

def iterations (db : Modules.Table) (s : World) (owner : String)
    (items : List Key) (body : List Iteration) : Option World := do
  let .true ← every (fun k => every (compareKey db s owner k) body) items | none
  return {s with checks := s.checks + items.length * body.length}

def repeatFreeze (db : Modules.Table) (s : World) (owner x : String) (start extra : Nat)
    (p : Path) (e : Runtime.Error) : Option World := do
  let values ← collection s owner x
  let m ← target db s owner p
  let limit := values.length + extra
  guard (start ≤ 4096 && limit ≤ 4096)
  let passed ← attempt db s.locals m e (limit - start)
  return {s with checks := s.checks + passed}

theorem every_iff {α} {f : α → Option Bool} {xs : List α} :
    every f xs = some true ↔ ∀ x ∈ xs, f x = some true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ member
      cases member
    · intro _
      rfl
  | cons x xs ih =>
    rw [every]
    cases h : f x with
    | none =>
      constructor
      · intro impossible; cases impossible
      · intro all
        have same := all x (.head _)
        rw [h] at same
        cases same
    | some b =>
      cases b with
      | false =>
        constructor
        · intro impossible; cases impossible
        · intro all
          have same := all x (.head _)
          rw [h] at same
          cases same
      | true =>
        change every f xs = some true ↔ _
        rw [ih]
        constructor
        · intro all y mem
          cases mem with
          | head => exact h
          | tail _ t => exact all _ t
        · exact fun all y t => all y (.tail _ t)

theorem all_iterations {db s owner items body after}
    (h : iterations db s owner items body = some after) :
    after.locals = s.locals ∧ after.checks = s.checks + items.length * body.length ∧
    ∀ k ∈ items, ∀ a ∈ body, compareKey db s owner k a = some true := by
  unfold iterations at h
  obtain ⟨b,passed,result⟩ := Objects.Assign.bind_some_iff.mp h
  cases b with
  | false => cases result
  | true =>
    cases result
    exact ⟨rfl,rfl,fun k member => every_iff.mp (every_iff.mp passed k member)⟩

end JsProof.Test262.ModuleNamespace
