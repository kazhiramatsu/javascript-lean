import ObjectKeyedVisit
import ObjectKeyedRecordLaws

/-!
Transition system for normal paths through seven ECMA-262 2025 Set
methods, §§24.2.4.5, 9–12, 15–16. Begin after the internal slot and
GetSetRecord operations. Every callback receives the latest state.
An unavailable or abrupt operation cannot prove normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Combine
structure Hooks (S : Type) where
  data : S → Table
  has : S → Value → Option (Bool × S)
  keys : S → Option S
  next : S → Option (Option Value × S)
  close : S → Option S

inductive Plan where
  | reject
  | asks
  | iterates
  deriving Repr, DecidableEq

def choose (op : Op) (n : Nat) (m : Size) : Plan :=
  match op with
  | .subset => if m.atLeast n then .asks else .reject
  | .superset => if m.above n then .reject else .iterates
  | .union | .symmetricDifference => .iterates
  | _ => if m.atLeast n then .asks else .iterates

inductive Answer where
  | built (data : Table)
  | truth (value : Bool)
  deriving Repr, DecidableEq

inductive Point where
  | start (size : Size)
  | ask (pos : Nat) (acc : Table)
  | pull (acc : Table)
  | done (answer : Answer)
  deriving Repr, DecidableEq

def finish (op : Op) (acc : Table) : Point :=
  match op with
  | .subset | .superset | .disjoint => .done (.truth true)
  | _ => .done (.built acc)

-- Difference snapshots before keys(). Union and symmetric difference
-- snapshot after GetIteratorFromMethod, including its next-method read.
def seed (op : Op) (before after : Table) : Table :=
  match op with
  | .difference => before
  | .union | .symmetricDifference => after
  | _ => []

def scanTable (op : Op) (live acc : Table) : Table :=
  if op = .difference then acc else live

def insertKey (k : Value) (acc : Table) : Table :=
  write (canonical k) (canonical k) acc

def contains (k : Value) (xs : Table) := (lookup (canonical k) xs).isSome

def asked (op : Op) (pos : Nat) (acc : Table) (k : Value) (found : Bool) : Point :=
  match op with
  | .difference => .ask pos (if found then erase k acc else acc)
  | .intersection => .ask pos (if found then insertKey k acc else acc)
  | .subset => if found then .ask pos acc else .done (.truth false)
  | .disjoint => if found then .done (.truth false) else .ask pos acc
  | _ => .ask pos acc

def breaks (op : Op) (k : Value) (live : Table) : Bool :=
  match op with
  | .superset => !contains k live
  | .disjoint => contains k live
  | _ => false

def pulled (op : Op) (k : Value) (live acc : Table) : Table :=
  match op with
  | .difference => erase (canonical k) acc
  | .intersection => if contains k live then insertKey k acc else acc
  | .union => insertKey k acc
  | .symmetricDifference =>
    if contains k live then erase (canonical k) acc else insertKey k acc
  | _ => acc

variable {S : Type}

def tick (o : Hooks S) (op : Op) (s : S) : Point → Option (Point × S)
  | .start m =>
    match choose op (size (o.data s)) m with
    | .reject => some (.done (.truth false),s)
    | .asks => some (.ask 0 (seed op (o.data s) (o.data s)),s)
    | .iterates => do
      let t ← o.keys s
      return (.pull (seed op (o.data s) (o.data t)),t)
  | .ask i acc =>
    match advance (scanTable op (o.data s) acc) (.openAt i) with
    | .done => some (finish op acc,s)
    | .yield e j => do
      let (b,t) ← o.has s e.key
      return (asked op j acc e.key b,t)
  | .pull acc => do
    let (next,t) ← o.next s
    match next with
    | none => return (finish op acc,t)
    | some k =>
      if breaks op k (o.data t) then
        return (.done (.truth false),← o.close t)
      return (.pull (pulled op k (o.data t) acc),t)
  | .done _ => none

def Step (o : Hooks S) (op : Op) (s t : S) (q : Point) : Point → Prop
  | .start m =>
    match choose op (size (o.data s)) m with
    | .reject => q = .done (.truth false) ∧ t = s
    | .asks => q = .ask 0 (seed op (o.data s) (o.data s)) ∧ t = s
    | .iterates => o.keys s = some t ∧ q = .pull (seed op (o.data s) (o.data t))
  | .ask i acc =>
    (Advanced (scanTable op (o.data s) acc) (.openAt i) .done ∧ q = finish op acc ∧ t = s) ∨
    ∃ e j b, Advanced (scanTable op (o.data s) acc) (.openAt i) (.yield e j) ∧
      o.has s e.key = some (b,t) ∧ q = asked op j acc e.key b
  | .pull acc =>
    (o.next s = some (none,t) ∧ q = finish op acc) ∨
    (∃ k, o.next s = some (some k,t) ∧ breaks op k (o.data t) = false ∧
      q = .pull (pulled op k (o.data t) acc)) ∨
    (∃ k u, o.next s = some (some k,u) ∧ breaks op k (o.data u) = true ∧
      o.close u = some t ∧ q = .done (.truth false))
  | .done _ => False

def run (o : Hooks S) (op : Op) : Nat → S → Point → Option (Answer × S)
  | 0, _, _ => none
  | _+1, s, .done answer => some (answer,s)
  | n+1, s, p => do
    let (q,t) ← tick o op s p
    run o op n t q

inductive Runs (o : Hooks S) (op : Op) : S → Point → Answer → S → Prop
  | endOf : Runs o op s (.done answer) answer s
  | more : Step o op s t q p → Runs o op t q answer z → Runs o op s p answer z

end Combine

end JsProof.Objects.Keyed
