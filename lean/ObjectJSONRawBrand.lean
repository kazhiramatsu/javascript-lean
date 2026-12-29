import ObjectJSONRaw

/-! IsRawJSON looks up a private internal slot. Creating an ordinary
object with an identical visible descriptor cannot create that slot.
SerializeJSONProperty emits the source verbatim after replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONRaw
open Values (Text)

def member (i : ObjectId) : Registry → Bool
  | [] => false
  | j::js => decide (i = j) || member i js

def isRaw (s : State) : Value → Bool
  | .object i => member i s.extra
  | _ => false

def Coherent (s : State) : Prop :=
  ∀ i, member i s.extra = true → ∃ xs, s.node i = some (frozen xs)

theorem empty (os : List Object) : Coherent ⟨os,[]⟩ := by
  intro _ impossible
  cases impossible

theorem branded (s : State) (xs : Text) :
    isRaw (create s xs).2 (.object (create s xs).1) = true := by
  change member s.nodes.length (s.nodes.length :: s.extra) = true
  rw [member,decide_eq_true (Eq.refl _)]
  rfl

theorem preserves {s : State} (valid : Coherent s) (xs : Text) :
    Coherent (create s xs).2 := by
  intro i yes
  have good := created s xs
  change member i ((create s xs).1 :: s.extra) = true at yes
  by_cases same : i = (create s xs).1
  · rw [same]
    exact ⟨xs,good.2.1⟩
  · rw [member,decide_eq_false same,Bool.false_or] at yes
    obtain ⟨ys,here⟩ := valid i yes
    exact ⟨ys,good.2.2.2 _ _ here⟩

theorem unchanged {s : State} (valid : Coherent s) (o : Object) :
    Coherent (s.allocate o).2 := by
  intro i branded
  obtain ⟨xs,old⟩ := valid i branded
  exact ⟨xs,Heap.allocate_preserves old _⟩

theorem ordinary {s : State} (valid : Coherent s) (o : Object) :
    isRaw (s.allocate o).2 (.object (s.allocate o).1) = false := by
  change member s.nodes.length s.extra = false
  cases hit : member s.nodes.length s.extra with
  | false => rfl
  | true =>
    obtain ⟨xs,here⟩ := valid s.nodes.length hit
    have fresh : s.node s.nodes.length = none := s.allocate_fresh o
    rw [fresh] at here
    cases here

theorem copy_unbranded {s : State} (valid : Coherent s) (xs : Text) :
    let (i,t) := create s xs
    let (j,u) := t.allocate (frozen xs)
    t.node i = u.node j ∧ isRaw u (.object i) = true ∧ isRaw u (.object j) = false := by
  dsimp only
  refine ⟨?_,branded s xs,ordinary (preserves valid xs) _⟩
  rw [Heap.node_allocate]
  exact (created s xs).2.1

def unbox (s : State) (i : ObjectId) : Option (Outcome Registry JSONWrite.Prepared) := do
  if isRaw s (.object i) then
    let (.normal (.primitive (.text xs)),t) ←
      Objects.get (fun _ _ _ h => (.typeError,h)) s i key (.object i) 1 | none
    return (.normal (.raw xs),t)
  else return (.normal (.value (.object i)),s)

theorem unboxes {s : State} {i xs} (brand : isRaw s (.object i) = true)
    (node : s.node i = some (frozen xs)) :
    unbox s i = some (.normal (.raw xs),s) := by
  rw [unbox,ite_eq_left brand,Objects.get_iff.mp (observed node _ _)]
  rfl

theorem raw_value {s : State} (valid : Coherent s) {i}
    (brand : isRaw s (.object i) = true) :
    ∃ xs, s.node i = some (frozen xs) ∧ unbox s i = some (.normal (.raw xs),s) := by
  obtain ⟨xs,node⟩ := valid i brand
  exact ⟨xs,node,unboxes brand node⟩

theorem verbatim {S : Type} {ops : JSONWrite.Ops S} {s t : Heap S} {frame : JSONWrite.Frame}
    {fuel holder k xs} (small : xs.length ≤ 9007199254740991)
    (ready : JSONWrite.Prepare ops frame.settings.filter s holder k (.normal (.raw xs),t)) :
    JSONWrite.Trace ops (fuel+1) frame s holder k (.normal (some xs),t) := by
  rw [JSONWrite.Trace]
  refine Reviver.Through.normal ready ?_
  rw [JSONWrite.Emit,JSONWrite.token,ite_eq_left small]
  rfl

end JsProof.Objects.JSONRaw
