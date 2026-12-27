import Test262ModuleTreeRead

/-!
Module cells, a shared projection of fresh data properties of the global
object and observable state. Every promise in this fragment is a native
promise of the single pristine realm. No constructor or prototype is
modified. Only code in the same module may assign its mutable variables.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (V Outcome normal undef)
open Objects

-- Immutable bindings have no stored value until their statement has
-- finished. An imported binding points to the exporter's cell.
abbrev Slots := List (Cell × Option V)

def lookup (ref : Cell) : Slots → Option (Option V)
  | [] => none
  | (k,v) :: rest => if k = ref then some v else lookup ref rest

def reserve (s : Source) : Slots :=
  (s.body.filterMap Instr.mutable).map (fun x => (⟨s.name,x⟩,some undef)) ++
  (s.body.filterMap Instr.exports).map (fun x => (⟨s.name,x⟩,none))

structure Frame where
  owner : Source
  capability : Option Nat
  rest : List Instr
  deriving Repr

inductive Reaction where
  | resume (f : Frame) (thenDo : Write)
  | fulfilled (moduleName : String)
  | change (target : Cell) (v : Datum) (child : Nat)
  | later (ref : Cell) (v : Datum) (child : Nat)
  | report (child : Nat)
  deriving Repr

abbrev Engine := Async.State Reaction
abbrev Job := Async.Job Reaction

inductive Event where
  | enter (source : String)
  | store (target : Cell) (v : V)
  | global (key : String) (v : Datum)
  | pause (source : String) (id : Nat)
  | resume (source : String)
  | exit (source : String)
  | finish (source : String)
  | change (target : Cell)
  | observe (ok : Bool)
  | done (bad : Bool)
  deriving Repr

structure World where
  engine : Engine
  slots : Slots
  global : List (String × Datum) := []
  pending : List String := []
  started : List String := []
  finished : List String := []
  reports : List Bool := []
  checks : List Bool := []
  failed : Bool := false
  trace : List Event := []
  deriving Repr

def initial (g : Graph) : World :=
  {engine := ({} : Engine).alloc, slots := g.flatMap reserve}

def log (w : World) (ev : Event) : World := {w with trace := ev :: w.trace}

def put (s : World) (ref : Cell) (v : V) :=
  log {s with slots := (ref,some v) :: s.slots} (.store ref v)

theorem put_here (s : World) (ref : Cell) (v) : lookup ref (put s ref v).slots = some (some v) := by
  change lookup ref ((ref,some v) :: s.slots) = _
  rw [lookup,ite_eq_left rfl]

theorem put_other (s : World) (ref other : Cell) (v) (h : ref ≠ other) :
    lookup other (put s ref v).slots = lookup other s.slots := by
  change lookup other ((ref,some v) :: s.slots) = _
  rw [lookup,ite_eq_right h]

def read (s : World) (ref : Cell) : Option V := do
  let some v ← lookup ref s.slots | none
  return v

def fetch (db : Modules.Table) (src : Source) (s : World) (x : String) : Option V := do
  read s (← src.locate db x)

theorem live {db src x ref v} (s : World) (ok : Source.locate src db x = some ref) :
    fetch db src (put s ref v) x = some v := by
  unfold fetch
  rw [ok]
  change read _ ref = _
  unfold read
  rw [put_here]
  rfl

theorem tdz {db src x ref s} (ok : Source.locate src db x = some ref)
    (empty : lookup ref s.slots = some none) :
    fetch db src s x = none := by
  unfold fetch
  rw [ok]
  change read s ref = _
  unfold read
  rw [empty]
  rfl

def initializeSlot (s : World) (ref : Cell) (v : V) : Option World := do
  let .none ← lookup ref s.slots | none
  return put s ref v

def assign (s : World) (ref : Cell) (v : V) : Option World := do
  let some _ ← lookup ref s.slots | none
  return put s ref v

def globalValue (x : String) : List (String × Datum) → Datum
  | [] => .undef
  | (name,v) :: tail => if name == x then v else globalValue x tail

def snapshot (s : World) (src x : String) : Option World :=
  initializeSlot s ⟨src,x⟩ (.scalar (globalValue x s.global))

def globalWrite (s : World) (x : String) (v : Datum) :=
  log {s with global := (x,v) :: s.global} (.global x v)

theorem captured {s src x t} (h : snapshot s src x = some t) (k : String) (v) :
    read (globalWrite t k v) ⟨src,x⟩ = some (.scalar (globalValue x s.global)) := by
  unfold snapshot initializeSlot at h
  obtain ⟨value,_,eq⟩ := Assign.bind_some_iff.mp h
  cases value with
  | some => contradiction
  | none =>
    cases eq
    change read (put s ⟨src,x⟩ (.scalar (globalValue x s.global))) ⟨src,x⟩ = _
    unfold read
    rw [put_here]
    rfl

def checkValue (s : World) (ok : Bool) :=
  log {s with checks := ok :: s.checks, failed := !ok} (.observe ok)

def report (s : World) (error : Bool) :=
  log {s with reports := error :: s.reports} (.done error)

def query (db : Modules.Table) (src : Source) (s : World) : Query → Option Bool
  | .value x expected => do return (← fetch db src s x).same (.scalar expected)
  | .temporal x => do
    let slot ← lookup (← src.locate db x) s.slots
    return slot.isNone
  | .instanceOf x => do
    match ← fetch db src s x with
    | .promise i => return (s.engine.lookup i).isSome
    | .scalar _ => return false
    | _ => none
  | .prototype x => do
    match ← fetch db src s x with
    | .promise i => return (s.engine.lookup i).isSome
    | .scalar .null | .scalar .undef => none
    | .scalar _ => return false
    | _ => none

end JsProof.Test262.ModuleTree
