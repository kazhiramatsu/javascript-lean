import Test262DynamicOnceBody
import Test262DynamicOnceReaction
import Test262DynamicActiveRun

/-!
A single stable host record with successful synchronous evaluation, one top-level capability and no then export. Loading follows the shared resolver. The first evaluation is triggered by the Module entry or one of the Script requests. Every namespace publication follows a successful top-level reaction. Hidden loader jobs are projected to individual completions. A cache hit reuses the same evaluation and never replays the state transformer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue)

-- The cache holds just one Module Record. The host key is checked
-- separately. A top-level capability is recorded on first evaluation.
structure Cache (α : Type) where
  cell : Option α := none
  promise : Async.State Unit := {}
  evaluations : Nat := 0
  deriving Repr

variable {α : Type}

def evaluate (action : Option α) (c : Cache α) : Option (Cache α) :=
  match c.cell with
  | some _ => some c
  | none => do
    let id := c.promise.fresh
    let e := c.promise.alloc
    let v ← action
    return ⟨some v,← e.settle id returned,c.evaluations+1⟩

def loaded (v : α) : Cache α :=
  ⟨some v,({} : Async.State Unit).alloc.notify 0 [] returned,1⟩

theorem first_evaluation {action : Option α} {v} (h : action = some v) :
    evaluate action {} = some (loaded v) := by rw [h]; rfl

theorem unavailable : evaluate (α := α) none {} = none := rfl

theorem retained (v : α) (action : Option α) :
    evaluate action (loaded v) = some (loaded v) ∧
    (loaded v).promise.lookup 0 = some (.settled returned) := ⟨rfl,rfl⟩

-- The loader consumes the top-level fulfillment through a reaction
-- whose own projection has no user observers. A publication is tagged
-- by both the client and the index of its dynamic import.
structure Address where
  outer : Bool
  id : Nat
  deriving Repr, DecidableEq

def publish (p : Client) (name : String) (action : Option α) (c : Cache α)
    (a : Address) : Option (Cache α × Address × Async.Outcome) := do
  let .namespaceObject ← DynamicActive.respond (.file name)
    ⟨a.id,.literal p.path,p.path,[]⟩ | none
  let c' ← evaluate action c
  let e ← c'.promise.subscribe 0 ()
  let [((),r)] := e.queue | none
  guard (r = returned)
  return ({c' with promise := {e with queue := []}},a,namespaceValue)

theorem published {p : Client} {name} (path : Modules.Parse.ascii p.path = some name)
    (action : Option α) (v : α) (a : Address) :
    publish p name action (loaded v) a = some (loaded v,a,namespaceValue) := by
  have ok : DynamicActive.respond (.file name) ⟨a.id,.literal p.path,p.path,[]⟩ =
      some .namespaceObject := DynamicActive.okName path
  rw [publish,ok]
  rfl

def subsequent (p : Client) (name : String) (action : Option α) :
    Cache α → List Address → Option (Cache α × List (Address × Async.Outcome))
  | c,[] => some (c,[])
  | c,a :: rest => do
    let (c',event) ← publish p name action c a
    let (last,events) ← subsequent p name action c' rest
    return (last,event :: events)

def reply (a : Address) := (a,namespaceValue)

theorem repeatable {p : Client} {name} (path : Modules.Parse.ascii p.path = some name)
    (action : Option α) (v : α) (ids : List Address) :
    subsequent p name action (loaded v) ids = some (loaded v,ids.map reply) := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    rw [subsequent,published path]
    refine Objects.Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,ih,rfl⟩

-- The module's first synchronous Evaluate turn happens once. Any
-- imports issued during that turn can observe it only through later
-- jobs. The top-level promise is already fulfilled at that boundary.
def drain (k : Profile) (name : String) (p : Client) (ids : List Address) := do
  let action := execute k name p
  let c ← evaluate action {}
  subsequent p name action c ids

theorem serviced {p : Client} {name k w}
    (path : Modules.Parse.ascii p.path = some name) (h : execute k name p = some w)
    (ids : List Address) : drain k name p ids = some (loaded w,ids.map reply) := by
  unfold drain
  refine Objects.Assign.bind_some_iff.mpr ⟨_,first_evaluation h,?_⟩
  exact repeatable path _ _ _

end JsProof.Test262.DynamicOnce
