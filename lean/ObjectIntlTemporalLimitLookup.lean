import ObjectIntlTemporalWallFind

/-!
The find callback for extreme dates requires the exact endpoint name.
Unlike the skipped-time tests it does not accept a shared field. A
miss is separate from reading value on the first successful object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLimit
open Values (Text)
open NumberSpan (Item Origin textValue)
open Options (ascii field)
open DateFraction (inspect)
open ArrayJoin (item)
open TemporalWall (heap Binding bound)

def endpoint (pair high : Bool) : Origin :=
  if pair then (if high then .finish else .start) else .shared

structure Query where
  kind : Text
  source : Option Text
  deriving DecidableEq, Repr, Lean.ToExpr

def Query.pair (q : Query) := q.source.isSome

def request (pair high : Bool) (kind : Text) : Query :=
  ⟨kind,if pair then some (endpoint pair high).name else none⟩

def accepts (q : Query) (p : Item) :=
  decide (p.kind = q.kind) && q.source.all fun s => decide (p.origin.name = s)

def find (q : Query) : List Item → Option Text
  | [] => none
  | x::xs => if accepts q x then some x.value else find q xs

theorem shared (k value high) :
    accepts (request true high k) ⟨k,value,.shared⟩ = false := by
  cases high <;> unfold accepts request <;> rw [decide_eq_true (rfl : k=k)] <;> rfl

inductive Scanned (h : Heap Unit) (q : Query) :
    Nat → List Item → Option Text → Prop
  | miss : Scanned h q i [] none
  | hit : Binding h q.pair i p → accepts q p = true →
      inspect h (1+i) (field "value") (textValue p.value) →
      Scanned h q i (p::rest) (some p.value)
  | next : Binding h q.pair i p → accepts q p = false →
      Scanned h q (i+1) rest reply → Scanned h q i (p::rest) reply

variable {ps : List Item}

theorem scan (q : Query) (small : ps.length ≤ Arrays.maxLength) (i : Nat) (rest : List Item)
    (suffix : ∀ j, item ps (i+j) = item rest j) :
    Scanned (heap q.pair ps) q i rest (find q rest) := by
  induction rest generalizing i with
  | nil => exact .miss
  | cons p more ih =>
    have hit : item ps i = some p := suffix 0
    obtain ⟨read,last⟩ := bound hit small q.pair
    rw [find]
    cases ok : accepts q p with
    | true => exact .hit read ok last
    | false =>
      refine .next read ok (ih _ ?_)
      intro j
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact suffix (j+1)

theorem looked (q) (small : ps.length ≤ Arrays.maxLength) :
    Scanned (heap q.pair ps) q 0 ps (find q ps) :=
  scan q small 0 ps (fun j => by rw [Nat.zero_add])

end JsProof.Objects.Intl.TemporalLimit
