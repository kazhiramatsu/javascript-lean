import Test262LiveImports
import Test262ModuleJobs

/-!
Static sibling modules, including a root that imports itself. Import
locations use the existing ResolveExport and link proofs. Requests remain
in source order even when they occur between executable statements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (V Outcome)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Runtime.Parse.Reader α
abbrev Cell := Modules.Binding

def internal := "*default*"

-- Promise creation does not itself unwrap a declared value.
inductive Input where
  | value (v : Datum)
  | resolved (v : Datum)
  | rejected (v : Datum)
  | variable (x : String)
  deriving Repr

inductive Write where
  | ignore
  | initialize (x : String)
  | assertion (expected : Datum)
  | caught (x : String)
  deriving Repr

inductive Query where
  | value (x : String) (expected : Datum)
  | temporal (x : String)
  | instanceOf (x : String)
  | prototype (x : String)
  deriving Repr

-- Each case is a complete statement or a part of one whose syntax is
-- checked by the reader. Only the root may report test completion.
inductive Instr where
  | declare (x : String) (init : Option Datum)
  | publish (x : String) (waits : Bool) (value : Input)
  | global (x : String) (value : Datum)
  | capture (x : String)
  | suspend (value : Input)
  | unreachable (value : Datum)
  | expect (q : Query)
  | awaited (x : String) (expected : Datum)
  | handle (x target : String)
  | change (x : String) (value : Datum)
  | later (x : String) (expected : Datum)
  | done
  deriving Repr

def Instr.asynchronous : Instr → Bool
  | .suspend _ | .publish _ true _ | .awaited .. | .handle .. | .unreachable _ => true
  | _ => false

def Instr.mutable : Instr → Option String
  | .declare x _ => some x
  | _ => none

def Instr.exports : Instr → Option String
  | .publish x .. | .capture x => some x
  | _ => none

def Instr.projects (i : Instr) : List Modules.Item :=
  match i.exports, i.mutable with
  | some x,_ =>
    [.declaration x .unsupported, .publish (if x == internal then "default" else x) x]
  | _,some x => [.declaration x .unsupported]
  | _,_ => []

structure Source where
  name : String
  requests : ModuleLive.Code
  body : List Instr
  deriving Repr

def Source.info (s : Source) :=
  Modules.record (s.requests.map (ModuleLive.project s.requests) ++ s.body.flatMap Instr.projects)

def Source.hasTLA (s : Source) := s.body.any Instr.asynchronous

-- Use constructive equality for membership when discharging link
-- invariants, independently of any ordering on identifiers.
def includesName (name : String) : List String → Bool
  | [] => false
  | head :: tail => if head = name then true else includesName name tail

theorem includes_iff (name : String) (xs : List String) :
    includesName name xs = true ↔ name ∈ xs := by
  induction xs with
  | nil => exact ⟨by intro h; contradiction,by intro h; cases h⟩
  | cons x xs ih =>
    rw [includesName,List.mem_cons]
    split
    next h => exact ⟨fun _ => .inl h.symm,fun _ => rfl⟩
    next h =>
      exact ⟨fun eq => .inr (ih.mp eq),fun p =>
        p.elim (fun same => False.elim (h same.symm)) ih.mpr⟩

-- Source-order request traversal ignores later occurrences of the same
-- request. A self edge links normally but does not wait for itself.
def Source.children (s : Source) : List String :=
  (Modules.requests s.info).eraseDups.filter (fun x => decide (x ≠ s.name))

def Source.locate (s : Source) (db : Modules.Table) (x : String) : Option Cell := do
  if s.info.locals.contains x then return ⟨s.name,x⟩
  let (r,key) ← ModuleLive.sourceOf x s.requests
  let .found ref ← ModuleLive.resolve db r.name key | none
  return ref

def Source.mutable (s : Source) (x : String) := (s.body.filterMap Instr.mutable).contains x

abbrev Graph := List Source

def database (sources : Graph) : Modules.Table :=
  sources.map fun u => (u.name,.valid u.info)

def find : Graph → String → Option Source
  | [],_ => none
  | s :: tail,n => if s.name == n then some s else find tail n

-- A sibling is independent. Dependencies between siblings and cycles
-- of length greater than one require a more general evaluation stack.
def arrange (root : Source) (other : Graph) : Option Graph := do
  guard (Modules.distinct ((root :: other).map Source.name))
  guard (other.all fun s => s.requests.isEmpty)
  let ordered ← root.children.mapM (find other)
  guard (ordered.length == other.length)
  guard (other.all fun s => includesName s.name root.children)
  return ordered

theorem self_absent (s : Source) : s.name ∉ s.children := by
  intro h
  obtain ⟨_,ne⟩ := List.mem_filter.mp h
  exact (of_decide_eq_true ne) rfl

theorem all_checked {α : Type} {xs : List α} {f : α → Bool} (h : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro x m; cases m
  | cons y ys ih =>
    rw [List.all_cons] at h
    obtain ⟨first,tail⟩ := (Bool.and_eq_true _ _).mp h
    intro x inside
    cases inside with
    | head => exact first
    | tail _ rest => exact ih tail x rest

theorem no_extras {r inputs output} (ok : arrange r inputs = some output) :
    ∀ s ∈ inputs, s.requests = [] ∧ s.name ∈ r.children := by
  unfold arrange at ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,empty,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,needed,_⟩ := Objects.Assign.bind_some_iff.mp ok
  have valid {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) : b = true := by
    cases b <;> first | rfl | contradiction
  intro s hs
  exact ⟨List.isEmpty_iff.mp (all_checked (valid empty) s hs),
    (includes_iff _ _).mp (all_checked (valid needed) s hs)⟩

end JsProof.Test262.ModuleTree
