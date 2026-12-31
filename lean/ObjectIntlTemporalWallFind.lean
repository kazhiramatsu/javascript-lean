import ObjectIntlTemporalWallClock
import ObjectIntlSubsecondRangeProbe

/-!
The destructuring callback reads both type and source on range parts
before applying the type check. On single parts no source slot even
exists. Stop at the first matching entry and read its value once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open NumberSpan (Item Origin refs textValue)
open DateFraction (inspect)
open ArrayJoin (item)
open Options (field ascii)
open Values (Text)

def City.field : City → Text
  | .apia => ascii "day"
  | .la => ascii "hour"

def City.side : City → Origin
  | .apia => .start
  | .la => .finish

def accepts (pair : Bool) (c : City) (p : Item) : Bool :=
  decide (p.kind = c.field) &&
    (!pair || decide (p.origin.name = c.side.name) || decide (p.origin.name = ascii "shared"))

def find (pair : Bool) (c : City) : List Item → Option Text
  | [] => none
  | p::ps => if accepts pair c p then some p.value else find pair c ps

def row (pair : Bool) (p : Item) : Object :=
  if pair then Subsecond.Range.row p else
    {properties:=[(field "type",.fresh (textValue p.kind)),(field "value",.fresh (textValue p.value))]}

def heap (pair : Bool) (ps : List Item) : Heap Unit :=
  ⟨ArrayJoin.Dense.array id (refs 1 ps)::ps.map (row pair),()⟩

structure Binding (h : Heap Unit) (pair : Bool) (k : Nat) (p : Item) : Prop where
  point : inspect h 0 (Assign.indexKey k) (.object (1+k))
  name : inspect h (1+k) (field "type") (textValue p.kind)
  source : pair = true → inspect h (1+k) (field "source") (textValue p.origin.name)

variable {ps : List Item}
section
variable {k p}

theorem slot (hit : item ps k = some p) (pair : Bool) :
    (Heap.mk (ps.map (row pair)) ()).node k = some (row pair p) := by
  induction ps generalizing k with
  | nil => cases hit
  | cons _ _ ih =>
    cases k with
    | zero => cases hit;rfl
    | succ _ => exact ih hit

theorem bound (hit : item ps k = some p) (small : ps.length ≤ Arrays.maxLength) (pair) :
    Binding (heap pair ps) pair k p ∧
      inspect (heap pair ps) (1+k) (field "value") (textValue p.value) := by
  have node : (heap pair ps).node (1+k) = some (row pair p) := by
    rw [Nat.add_comm];exact slot hit pair
  have count : (refs 1 ps).length ≤ Arrays.maxLength := by rw [NumberSpan.count];exact small
  have prop := ArrayJoin.Dense.property id count (NumberSpan.lookup hit 1)
  have root : (heap pair ps).node 0 = some (ArrayJoin.Dense.array id (refs 1 ps)) := rfl
  refine ⟨⟨fun _ => ⟨_,.own root prop,.data⟩,?_,?_⟩,?_⟩
  · cases pair <;> exact fun _ => ⟨_,.own node rfl,.data⟩
  · rintro rfl;exact fun _ => ⟨_,.own node rfl,.data⟩
  · cases pair <;> exact fun _ => ⟨_,.own node rfl,.data⟩

end

inductive Search (h : Heap Unit) (pair : Bool) (c : City) :
    Nat → List Item → Option Text → Prop
  | miss : Search h pair c i [] none
  | hit : Binding h pair i p → accepts pair c p = true →
      inspect h (1+i) (field "value") (textValue p.value) →
      Search h pair c i (p::rest) (some p.value)
  | next : Binding h pair i p → accepts pair c p = false →
      Search h pair c (i+1) rest reply → Search h pair c i (p::rest) reply

theorem search (c pair) (small : ps.length ≤ Arrays.maxLength) (i : Nat) (rest : List Item)
    (suffix : ∀ j, item ps (i+j) = item rest j) :
    Search (heap pair ps) pair c i rest (find pair c rest) := by
  induction rest generalizing i with
  | nil => exact .miss
  | cons p more ih =>
    have hit : item ps i = some p := suffix 0
    obtain ⟨read,last⟩ := bound hit small pair
    rw [find]
    cases ok : accepts pair c p with
    | true => exact .hit read ok last
    | false =>
      refine .next read ok (ih _ ?_)
      intro j
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact suffix (j+1)

theorem ordered (c pair) (small : ps.length ≤ Arrays.maxLength) :
    Search (heap pair ps) pair c 0 ps (find pair c ps) :=
  search c pair small 0 ps (fun j => by rw [Nat.zero_add])

end JsProof.Objects.Intl.TemporalWall
