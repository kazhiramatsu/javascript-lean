import FlowTemporalWrongAccess

/-!
Recover the actual accessor identity rather than choosing a getter.
An arbitrary continuation cannot cause the required TypeError after
a normal return. Taking both continuations to return undefined forces
the first field to be the particular own accessor invoked by the test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


def getterAt (w : World S) (target : Target) (i : ObjectId) : Option ObjectId := do
  let o ← w.heap.node i
  let .accessor reader _ _ _ ← o.own (first target).key | none
  reader

def OwnGetter (w : World S) (target : Target) (i getter : ObjectId) :=
  ∃ o setter enum config, w.heap.node i = some o ∧
    o.own (first target).key = some (.accessor (some getter) setter enum config)

theorem getter_iff : getterAt w target i = some getter ↔ OwnGetter w target i getter := by
  unfold getterAt
  constructor
  · intro hit
    cases node : w.heap.node i with
    | none => rw [node] at hit; cases hit
    | some o =>
      rw [node] at hit
      dsimp only [Option.bind_eq_bind,Option.bind] at hit
      cases own : o.own (first target).key with
      | none => rw [own] at hit; cases hit
      | some d =>
        rw [own] at hit
        cases d with
        | data => cases hit
        | accessor reader setter enum config =>
          change reader = some getter at hit
          rw [hit] at own
          exact ⟨_,_,_,_,node,own⟩
  · rintro ⟨_,_,_,_,node,own⟩
    simp only [node,own,Option.bind_eq_bind,Option.bind]

theorem actual_getter (ok : AccessorFailure w target i getter) : OwnGetter w target i getter := by
  let other : Calls S := fun _ _ _ h => (.normal .undef,h)
  let next : Continue S := fun _ _ h => (.normal .undef,h)
  obtain ⟨result,path,read⟩ := ok.2.2.2 other next
  cases path with
  | missing => cases read
  | parent _ _ _ tail => cases tail
  | own node found =>
    have value := Objects.read_iff.mp read
    rename_i desc
    cases desc with
    | data => cases value
    | accessor reader setter enum config =>
      cases reader with
      | none => cases value
      | some g =>
        change handle w target getter other next g (.object i) [] w.heap = _ at value
        by_cases eq : g = getter
        · subst g; exact ⟨_,_,_,_,node,found⟩
        · rw [handle,ite_eq_right eq] at value
          cases value

theorem unbranded_throw (empty : w.internal i = none) (has : OwnGetter w target i getter)
    (other : Calls S) (next : Continue S) :
    Get (handle w target getter other next) w.heap i (first target).key (.object i) 1
      (.typeError,w.heap) := by
  obtain ⟨o,_,_,_,node,own⟩ := has
  have gate : Gate.allows w.slots (.object i) (.require (owner target)) = false := by
    change w.slots i (owner target) = false
    rw [World.slots,empty]
  have rejected : handle w target getter other next getter (.object i) [] w.heap =
      (.typeError,w.heap) := by
    rw [handle,ite_eq_left rfl,Temporal.rejected gate]
    rfl
  exact ⟨_,.own node own,rejected ▸ Objects.Read.getter⟩

theorem accessor_iff :
    AccessorFailure w target i getter ↔
    w.internal i = none ∧ Reads w i (leading target) ∧ getterAt w target i = some getter :=
  ⟨fun ok => ⟨ok.1,ok.2.1,getter_iff.mpr (actual_getter ok)⟩,
    fun ⟨slot,initial,found⟩ => ⟨slot,initial,first_field _,unbranded_throw slot (getter_iff.mp found)⟩⟩

end JsProof.Test262.TemporalWrongComposition
