import Test262ModuleAncestorsLaws
import Test262AsyncPromise

/-!
ECMA-262 §16.2.1.6.1.3.1, InnerModuleEvaluation. This projection
covers successful static traversals. Body effects are replayed in the
order recorded by the traversal. Jobs cannot run during this walk.
Keep an active DFS stack and the root of each completed component.
An edge within the stack updates a low index. An edge to a component
already popped from it instead uses that component's root.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleTraversal
open ModuleAncestors (Names)

structure Source where
  imports : Names
  pauses : List Values.Datum := []
  deriving Repr

def Source.awaits (src : Source) := !src.pauses.isEmpty

abbrev Code := List (String × Source)

def Code.awaited (db : Code) (name : String) :=
  (db.lookup name).any Source.awaits

structure Mark where
  index : Nat
  low : Nat
  deriving Repr

abbrev Stack := List (String × Mark)
abbrev Roots := List (String × String)

structure Plan where
  fresh : Nat := 0
  stack : Stack := []
  roots : Roots := []
  order : Names := []
  edges : List (String × String) := []
  initial : Names := []
  deriving Repr

def Plan.known (p : Plan) (name : String) :=
  (p.stack.lookup name).isSome || (p.roots.lookup name).isSome

def Plan.enter (p : Plan) (x : String) : Plan :=
  {p with fresh := p.fresh + 1, stack := (x,⟨p.fresh,p.fresh⟩) :: p.stack}

def lower (x : String) (n : Nat) : Stack → Option Stack
  | [] => none
  | (name,m) :: rest =>
    if name = x then some ((x,{m with low := min m.low n}) :: rest)
    else do return (name,m) :: (← lower x n rest)

def Plan.block (p : Plan) (x dep : String) : Plan :=
  if ModuleAncestors.member dep p.order then {p with edges := p.edges ++ [(dep,x)]}
  else p

def Plan.connect (p : Plan) (x dep : String) : Option Plan := do
  if let some m := p.stack.lookup dep then
    let stack ← lower x m.low p.stack
    return Plan.block {p with stack} x dep
  let root ← p.roots.lookup dep
  return p.block x root

theorem inside {p : Plan} {x dep m stack} (found : p.stack.lookup dep = some m)
    (ok : lower x m.low p.stack = some stack) :
    p.connect x dep = some (Plan.block {p with stack} x dep) := by
  simp only [Plan.connect,found,ok,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem outside {p : Plan} {x dep owner} (left : p.stack.lookup dep = none)
    (found : p.roots.lookup dep = some owner) :
    p.connect x dep = some (p.block x owner) := by
  simp only [Plan.connect,left,found,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem external_wait {p : Plan} {x dep owner} (left : p.stack.lookup dep = none)
    (found : p.roots.lookup dep = some owner) (waiting : owner ∈ p.order) :
    p.connect x dep = some {p with edges := p.edges ++ [(owner,x)]} := by
  rw [outside left found,Plan.block,ite_eq_left (ModuleAncestors.member_iff.mpr waiting)]

def release (root : String) : Stack → Roots → Option (Stack × Roots)
  | [],_ => none
  | (k,_) :: rest,closed =>
    let seen := (k,root) :: closed
    if k = root then some (rest,seen) else release root rest seen

def Plan.close (p : Plan) (x : String) : Option Plan := do
  let m ← p.stack.lookup x
  if m.index ≠ m.low then return p
  let (stack,roots) ← release x p.stack p.roots
  return {p with stack,roots}

def Plan.exit (p : Plan) (db : Code) (x : String) : Option Plan :=
  let waiting := p.edges.any (fun e => e.2 == x)
  let order := if waiting || Code.awaited db x then p.order ++ [x] else p.order
  let initial := if waiting then p.initial else p.initial ++ [x]
  Plan.close {p with order,initial} x

inductive Task where
  | visit (name : String)
  | attach (parent child : String)
  | finish (name : String)
  deriving Repr

def tasks (x : String) (deps : Names) : List Task :=
  deps.flatMap (fun dep => [Task.visit dep,.attach x dep]) ++ [.finish x]

def step (db : Code) (p : Plan) : Task → Option (Plan × List Task)
  | .visit x => do
    if p.known x then return (p,[])
    let src ← db.lookup x
    return (p.enter x,tasks x src.imports)
  | .attach x dep => do return (← p.connect x dep,[])
  | .finish x => do return (← p.exit db x,[])

theorem revisit {db p x} (known : Plan.known p x = true) :
    step db p (.visit x) = some (p,[]) := by
  rw [step,ite_eq_left known]; rfl

def visit (db : Code) : Nat → Plan → List Task → Option Plan
  | 0,_,_ => none
  | _+1,p,[] => some p
  | fuel+1,p,k::ks => do
    let (q,more) ← step db p k
    visit db fuel q (more ++ ks)

inductive Visits (db : Code) : Plan → List Task → Plan → Prop where
  | nil : Visits db p [] p
  | next : step db p k = some (q,more) → Visits db q (more ++ ks) last →
      Visits db p (k::ks) last

theorem visited {db fuel p work last} (ok : visit db fuel p work = some last) :
    Visits db p work last := by
  induction fuel generalizing p work with
  | zero => cases ok
  | succ fuel ih =>
    cases work with
    | nil => cases ok; exact .nil
    | cons k ks =>
      cases advanced : step db p k with
      | none => simp only [visit,advanced,Option.bind_eq_bind,Option.bind_none] at ok; contradiction
      | some pair =>
        obtain ⟨q,more⟩ := pair
        simp only [visit,advanced,Option.bind_eq_bind,Option.bind_some] at ok
        exact .next advanced (ih ok)

theorem Visits.unique {db p ks t u} (a : Visits db p ks t) (b : Visits db p ks u) :
    t = u := by
  induction a generalizing u with
  | nil => cases b; rfl
  | next stepA _ ih =>
    cases b with
    | next stepB run =>
      cases Option.some.inj (stepA.symm.trans stepB)
      exact ih run

def Plan.graph (p : Plan) (db : Code) : ModuleAncestors.Graph where
  order := p.order
  parents := fun x => p.edges.filterMap (fun e => if e.1 = x then some e.2 else none)
  hasAwait := Code.awaited db

def Plan.waiting (p : Plan) : ModuleAncestors.State where
  pending := fun x => (p.edges.filter (fun e => e.2 == x)).length

end JsProof.Test262.ModuleTraversal
