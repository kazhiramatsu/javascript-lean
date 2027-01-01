import FlowClassCopyRelation

/-! A single source property suffices to distinguish assignment from
    object spread. The same Get may already have changed the target.
    A configurable setter then throws on Set, while data creation
    replaces it without invoking the setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PropertyTransfer
open Objects (Heap ObjectId Key Object)
open Objects.Assign (Ops Event Request Trace)
open Linear (Code effect sequence machine runs_iff)
variable {S A B : Type}
open Objects.Assign (copyKey ordinary each)
variable {h u t : Heap S} {i j : ObjectId} {k : Key}
  {source target : Object} {d : Objects.Descriptor} {v err : Objects.Value}
  {call : Objects.Calls S} {fire : OrdinaryAccess.Dispatcher S Empty Empty}
  {getter : Option ObjectId} {setter : ObjectId} {enumerable : Bool}

theorem setter_attempt (dest : u.node i = some target)
    (field : target.own k = some (.accessor getter (some setter) enumerable true))
    (raises : call setter (.object i) [v] u = (.throwValue err,t)) :
    Objects.Set call u i k v (.object i) u.nodes.length (.throwValue err,t) := by
  have found : Objects.Search u i k u.nodes.length
      (some ⟨i,.accessor getter (some setter) enumerable true⟩) := by
    have live := Heap.node_lt dest
    cases size : u.nodes.length with
    | zero => rw [size] at live; exact False.elim (Nat.not_lt_zero _ live)
    | succ => exact .own dest field
  refine ⟨_,found,?_⟩
  have write : Objects.Write call u k v (.object i)
      (some (.accessor getter (some setter) enumerable true))
      (Objects.Outcome.map (fun _ => true) (call setter (.object i) [v] u)) := .setter
  rw [raises] at write
  exact write

def events (j i : ObjectId) (k : Key) (d : Objects.Descriptor) (v : Objects.Value)
    (result : Objects.Completion Bool) : List Event :=
  [.own j k (.normal (some d)), .read j k (.normal v), .write i k v result]

theorem distinct_writes (ok : OrdinaryAccess.Dispatches machine fire call)
    (node : h.node j = some source) (found : source.own k = some d)
    (visible : d.enumerable = true)
    (read : Objects.Get call h j k (.object j) h.nodes.length (.normal v,u))
    (dest : u.node i = some target)
    (field : target.own k = some (.accessor getter (some setter) enumerable true))
    (raises : call setter (.object i) [v] u = (.throwValue err,t)) :
    Execution (assignment fire Objects.Assign.noBox) h (copyKey i j k)
      ⟨.throwValue err,t,events j i k d v (.throwValue err)⟩ ∧
    Execution (creating (assignment fire Objects.Assign.noBox)) h (copyKey i j k)
      ⟨.normal (),u.setNode i (target.put k (.fresh v)),events j i k d v (.normal true)⟩ := by
  have valid : Objects.Copy.canCreate target k = true := by
    rw [Objects.Copy.canCreate,field]
    rfl
  constructor
  · apply (executed (assignment_iff ok Objects.Assign.noBox)).mpr
    exact (Objects.Assign.ordinary_write_thrown node found visible read
      (setter_attempt dest field raises) _).1
  · apply (executed (creating_iff (assignment_iff ok Objects.Assign.noBox))).mpr
    exact Objects.Copy.creates_data node found visible read dest valid

theorem single {X : Type} (ops : Ops S) (step : X → Objects.Assign.Plan Unit) (x : X) :
    (each step [x]).run ops h = (step x).run ops h := by
  rw [each,Objects.Assign.Plan.run_bind]
  cases (step x).run ops h with
  | none => rfl
  | some trace =>
    rcases trace with ⟨⟨⟩|_|_,state,log⟩ <;> try rfl
    change some (Trace.mk (.normal ()) state (log ++ [])) = _
    rw [List.append_nil]

theorem setter_difference (ok : OrdinaryAccess.Dispatches machine fire call)
    (node : h.node j = some source) (only : source.ownKeys = [k])
    (found : source.own k = some d) (visible : d.enumerable = true)
    (read : Objects.Get call h j k (.object j) h.nodes.length (.normal v,u))
    (dest : u.node i = some target)
    (field : target.own k = some (.accessor getter (some setter) enumerable true))
    (raises : call setter (.object i) [v] u = (.throwValue err,t)) :
    Execution (assignment fire Objects.Assign.noBox) h
      (Objects.Assign.program (.object i) [.object j])
      ⟨.throwValue err,t,.keys j (.normal [k])::events j i k d v (.throwValue err)⟩ ∧
    Execution (creating (assignment fire Objects.Assign.noBox)) h
      (Objects.Copy.program i (.object j) [])
      ⟨.normal (),u.setNode i (target.put k (.fresh v)),
        .keys j (.normal [k])::events j i k d v (.normal true)⟩ := by
  obtain ⟨assign,spread⟩ := distinct_writes ok node found visible read dest field raises
  have first := (executed (assignment_iff ok Objects.Assign.noBox)).mp assign
  have second := (executed (creating_iff (assignment_iff ok Objects.Assign.noBox))).mp spread
  have listed := Objects.Assign.ordinary_keys node call Objects.Assign.noBox
  rw [only] at listed
  constructor
  · apply (assign_iff (assignment_iff ok Objects.Assign.noBox)).mpr
    apply Objects.Assign.assigns_iff.mp
    rw [Objects.Assign.transfer_run,single]
    change Objects.Assign.finish i ((Objects.Assign.copyObject i j).run (ordinary call) h) = _
    rw [Objects.Assign.snapshot i listed,single,first]
    rfl
  · apply (spread_iff (assignment_iff ok Objects.Assign.noBox)).mpr
    apply Objects.Copy.copies_iff.mp
    rw [Objects.Copy.snapshot i [] listed,Objects.Copy.retaining,single,second]
    rfl

end JsProof.Flow.PropertyTransfer
