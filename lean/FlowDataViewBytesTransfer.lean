import FlowDataViewBytesArgument

/-!
Transfer only after the capacity check. A write appends one encoded
change to the newest-first history. A read may rely on a recent matching
NaN store. Other ambiguous observations are blocked just as in inspect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def load (a : Access) : Code World Event :=
  .read fun h =>
    if clean a.span h.writes then
      let raw := a.span.read (replay Update.word h.writes)
      .done (.read a (a.op.format.decode raw))
    else if recentNaN a.span a.op.format h.writes then
      .done (.read a (.primitive (.number .nan)))
    else .blocked "ambiguous NaN bytes"

theorem load_eq (a : Access) (h : World) :
    effect (load a) h = do
      let value ← inspect a.span a.op.format h.writes
      return (.read a value,h) := by
  rw [load,effect,inspect]
  cases clean a.span h.writes with
  | true => rfl
  | false => cases recentNaN a.span a.op.format h.writes <;> rfl

theorem determined {pick : Encoding} (ran : Trace (load a) h (.read a v) t)
    (allowed : Admits pick h.writes) :
    t = h ∧ a.op.format.decode (a.span.read (replay pick h.writes)) = v := by
  rw [Trace,trace_iff,load_eq] at ran
  obtain ⟨x,seen,done⟩ := Assign.bind_some_iff.mp ran
  cases done
  exact ⟨rfl,inspect_exact allowed seen⟩

def save (a : Access) : Code World Event :=
  insist a.op.write (fetch a.payload fun value =>
    fetch (a.op.format.encode value) fun encoded =>
      let update : Update := ⟨a.span,a.op.format,encoded.1,encoded.2⟩
      .read fun h => .write {h with writes := update::h.writes} (.done (.wrote a update)))

theorem save_eq (a : Access) (h : World) :
    effect (save a) h = do
      let w ← a.update
      return (.wrote a w,{h with writes := w::h.writes}) := by
  rw [save,Access.update]
  cases a.op.write with
  | false => rfl
  | true =>
    cases a.payload with
    | none => rfl
    | some value =>
      dsimp only [insist,fetch,guard,pure,Option.bind_eq_bind,Option.bind]
      cases a.op.format.encode value with
      | none => rfl
      | some pair => cases pair; rfl

def transfer : Except Failure Access → Code World Event
  | .error why => .done (.failed why)
  | .ok a => if a.op.write then save a else load a

theorem transfer_eq (h : World) (s : State) (answer : Except Failure Access) :
    effect (transfer answer) {h with scope := s} = DataViewBytes.finish h s answer := by
  cases answer with
  | error => rfl
  | ok a =>
    rw [transfer,DataViewBytes.finish]
    split
    · exact save_eq _ _
    · exact load_eq _ _

theorem transfer_iff {answer : Except Failure Access} :
    Trace (transfer answer) {h with scope := s} event t ↔ Completed h s answer event t := by
  rw [Trace,trace_iff,transfer_eq,completed_iff]

end JsProof.Test262.DataViewBytesComposition
