import ObjectIntlTemporalWallFind

/-!
ECMA-262 Array.prototype.find. Destructuring reads type and, for range
observers, source before testing the callback. Only a hit projects the
value. A miss yields undefined without ever touching the value slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open NumberSpan (Item textValue)
open TemporalWall (Binding heap)
open ArrayJoin (item)
open DateFraction (inspect)
open Options (field)
open Values (Text)

abbrev Predicate := Item → Bool

def find (ok : Predicate) : List Item → Option Text
  | [] => none
  | p::ps => if ok p then some p.value else find ok ps

inductive Search (h : Heap Unit) (range : Bool) (ok : Predicate) :
    Nat → List Item → Option Text → Prop
  | miss : Search h range ok i [] none
  | hit : Binding h range i p → ok p = true →
      inspect h (1+i) (field "value") (textValue p.value) →
      Search h range ok i (p::rest) (some p.value)
  | next : Binding h range i p → ok p = false →
      Search h range ok (i+1) rest reply → Search h range ok i (p::rest) reply

variable {ps : List Item}

theorem sublist (ok : Predicate) (range) (small : ps.length ≤ Arrays.maxLength)
    (i : Nat) (rest : List Item) (suffix : ∀ j, item ps (i+j) = item rest j) :
    Search (heap range ps) range ok i rest (find ok rest) := by
  induction rest generalizing i with
  | nil => exact .miss
  | cons p more ih =>
    have hit : item ps i = some p := suffix 0
    obtain ⟨read,last⟩ := TemporalWall.bound hit small range
    rw [find]
    cases yes : ok p with
    | true => exact .hit read yes last
    | false =>
      refine .next read yes (ih _ ?_)
      intro j
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact suffix (j+1)

theorem ordered (ok range) (small : ps.length ≤ Arrays.maxLength) :
    Search (heap range ps) range ok 0 ps (find ok ps) :=
  sublist ok range small 0 ps (fun j => by rw [Nat.zero_add])

theorem result {h range ok i v}
    (run : Search h range ok i ps v) : find ok ps = v := by
  induction run with
  | miss => rfl
  | hit _ yes _ => rw [find,ite_eq_left yes]
  | next _ no _ ih => rw [find,no]; exact ih

end JsProof.Objects.Intl.LunarFields
