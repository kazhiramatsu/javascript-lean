import Test262ModuleDeferredGraph

/-!
GatherAsynchronousTransitiveDependencies and the evaluation list in
InnerModuleEvaluation. For a linked synchronous module the traversal
continues through every request, including deferred requests. It stops
at the first asynchronous module on each path. The ordinary evaluation
of that module is responsible for its own dependencies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Values

inductive Reaction where
  | resume (name : String) (promise : Nat) (after : Datum)
  | complete (name : String)
  deriving Repr

structure Parent where
  name : String
  children : List String
  before : Datum
  after : Datum
  deriving Repr

structure World where
  events : Option (List Datum) := none
  started : List String := []
  finished : List String := []
  waiting : List Parent := []
  promises : Async.State Reaction := {}
  deriving Repr

/-- Unvisited, linked modules are looked up from the supplied graph.
    Nodes already visited in this search are skipped. A completed node
    has only one supported completion here, namely normal completion. -/
inductive Search where
  | skip
  | retain
  | descend (requests : List String)
  deriving Repr

def search (p : Program) (w : World) (seen : List String) (x : String) : Option Search := do
  if seen.contains x || w.finished.contains x then return .skip
  let d ← p.find x
  if w.started.contains x || d.body.async then return .retain
  return .descend (d.edges.map fun e => e.request.name)

def gather (p : Program) (w : World) : Nat → List String → List String → Option (List String)
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,seen,x::xs => do
    match ← search p w seen x with
    | .skip => gather p w fuel (x::seen) xs
    | .retain => return x :: (← gather p w fuel (x::seen) xs)
    | .descend more => gather p w fuel (x::seen) (more ++ xs)

inductive Gathers (p : Program) (w : World) :
    List String → List String → List String → Prop where
  | empty : Gathers p w seen [] []
  | done : search p w seen x = some .skip →
      Gathers p w (x::seen) xs out → Gathers p w seen (x::xs) out
  | first : search p w seen x = some .retain →
      Gathers p w (x::seen) xs out → Gathers p w seen (x::xs) (x::out)
  | next : search p w seen x = some (.descend more) →
      Gathers p w (x::seen) (more ++ xs) out → Gathers p w seen (x::xs) out

theorem gathered {p w f seen todo out} (ok : gather p w f seen todo = some out) :
    Gathers p w seen todo out := by
  induction f generalizing seen todo out with
  | zero => cases ok
  | succ f ih =>
    cases todo with
    | nil => cases ok; exact .empty
    | cons x xs =>
      rw [gather] at ok
      obtain ⟨d,h,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases d with
      | skip => exact .done h (ih ok)
      | descend more => exact .next h (ih ok)
      | retain =>
        obtain ⟨_,tail,ok⟩ := Objects.Assign.bind_some_iff.mp ok
        cases ok
        exact .first h (ih tail)

theorem first_async {p : Program} {w : World} {x d} (found : p.find x = some d)
    (fresh : w.finished.contains x = false) (awaits : d.body.async = true) (n : Nat) :
    gather p w (n+2) [] [x] = some [x] := by
  have q : search p w [] x = some .retain := by
    unfold search
    rw [fresh,found]
    change (if (w.started.contains x || d.body.async) = true then some Search.retain
      else some (.descend (d.edges.map fun e => e.request.name))) = some .retain
    rw [awaits,Bool.or_true]
    rfl
  rw [gather,q]
  rfl

def pushUnique (xs : List String) (x : String) :=
  if xs.contains x then xs else xs ++ [x]

def required (p : Program) (w : World) : Edge → Option (List String)
  | .deferred x _ => gather p w (Modules.loadBudget p.database) [] [x]
  | e => some [e.request.name]

def collect (p : Program) (w : World) : List Edge → List String → Option (List String)
  | [],acc => some acc
  | e::es,acc => do
    let more ← required p w e
    collect p w es (more.foldl pushUnique acc)

theorem shared_dependency (xs : List String) (x : String) (seen : xs.contains x = true) :
    pushUnique xs x = xs := by unfold pushUnique; rw [seen]; rfl

theorem eager_request (p : Program) (w : World) (x : String) :
    collect p w [.eager x] [] = some [x] := rfl

end JsProof.Test262.ModuleDeferredGraph
