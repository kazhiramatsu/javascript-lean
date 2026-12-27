import ObjectKeyedRoundTrip

/-!
At every visit a NaN key has the same semantic identity, independent
of the operation that produced it. The first insertion allocates an entry.
Later Map writes replace its value. Set.add leaves the entry unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace RoundTrip
def nan : Value := .primitive (.number .nan)

def previous : Nat → Value
  | 0 => .undef
  | i+1 => count i

def before (b : Kind) : Nat → Table
  | 0 => []
  | i+1 => singleton nan (recorded b nan (count i))

def visit (b : Kind) (id : ObjectId) (i : Nat) : List Action :=
  let first := (Request.has nan,flag (decide (0 < i)))
  if b.paired then
    [first,(.get nan,previous i),(.store nan (count i),.object id),
      (.size,count 1),(.get nan,count i)]
  else
    [first,(.store nan .undef,.object id),(.size,count 1),(.has nan,flag true)]

def visits (b : Kind) (id : ObjectId) : Nat → Nat → List Action
  | _,0 => []
  | i,n+1 => visit b id i ++ visits b id (i+1) n

theorem nan_map (reg : Registered) (id : ObjectId) (i : Nat) :
    Trace reg .map id (before .map i) (visit .map id i) (before .map (i+1)) := by
  cases i with
  | zero =>
    exact .next (.has (o := none) rfl) (.next (.get (o := none) rfl rfl)
      (.next (.stored rfl) (.next (.size rfl) (.next (.get rfl rfl) .done))))
  | succ n =>
    have h := singleton_hit (b := .map) (reg := reg) rfl nan (count n)
    exact .next (.has h) (.next (.get rfl h)
      (.next (replaced rfl nan (count n) (count (n+1))) (.next (.size rfl)
      (.next (.get rfl (singleton_hit rfl nan (count (n+1)))) .done))))

theorem nan_set (reg : Registered) (id : ObjectId) (i : Nat) :
    Trace reg .set id (before .set i) (visit .set id i) (before .set (i+1)) := by
  have h := singleton_hit (b := .set) (reg := reg) rfl nan nan
  cases i with
  | zero =>
    exact .next (.has (o := none) rfl) (.next (.stored rfl)
      (.next (.size rfl) (.next (.has h) .done)))
  | succ n =>
    exact .next (.has h) (.next (replaced rfl nan nan .undef)
      (.next (.size rfl) (.next (.has h) .done)))

theorem all_nan (reg : Registered) (b : Kind) (strong : b.weak = false)
    (id : ObjectId) (i n : Nat) :
    Trace reg b id (before b i) (visits b id i n) (before b (i+n)) := by
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    rw [visits,← Nat.add_assoc, Nat.add_right_comm i n 1]
    apply Trace.append _ (ih (i+1))
    cases b with
    | map => exact nan_map reg id i
    | set => exact nan_set reg id i
    | _ => cases strong

end RoundTrip

end JsProof.Objects.Keyed
