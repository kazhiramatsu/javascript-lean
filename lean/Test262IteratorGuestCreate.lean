import Test262IteratorGuestCalls

/-! CreateIteratorFromClosure uses the intrinsic helper prototype
of the method being called. Allocation records an independent
suspended-start frame, indexed by the allocated identifier. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuest
open Objects
open GeneratorMeta (V guarded key)
open IteratorTrace (Memory Cell Response Frame data setFrame required helperProto)
open IteratorRealms (Side)
open IteratorPlan (Method)
open Iteration.Guard (Limit Entered)
open Assignment.Closing (Hooks)

def operation : Method → V → Option Limit → Option Iteration.Helper.Op
  | .drop,_,some k => some (.drop k)
  | .take,_,some k => some (.take k)
  | .map,.object fn,none => some (.map fn)
  | .flatMap,.object fn,none => some (.flatMap fn)
  | .filter,.object fn,none => some (.filter fn)
  | _,_,_ => none

theorem lazy {m arg k op} (ok : operation m arg k = some op) : m.suspends = true := by
  cases m <;> first | rfl | cases ok

def opening (record : Iteration.Record) (op : Iteration.Helper.Op) : Frame :=
  ⟨record,⟨op,0⟩,.suspendedStart⟩

def shell (r : Side) : Object := {prototype := some (r.atId helperProto)}

def create (r : Side) (h : Memory) (record : Iteration.Record) (op : Iteration.Helper.Op) : ObjectId × Memory :=
  let (j,t) := h.allocate (shell r)
  (j,setFrame t j (opening record op))

theorem creation {r h record op j t} (ok : create r h record op = (j,t)) :
    h.node j = none ∧ t.node j = some (shell r) ∧
    (data t).frames.lookup j = some (opening record op) := by
  cases ok
  refine ⟨h.allocate_fresh (shell r),h.node_allocate (shell r),?_⟩
  change ((h.nodes.length,opening record op) :: (data h).frames).lookup h.nodes.length = _
  rw [List.lookup,show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]

theorem main_creation {m arg k op} (ok : operation m arg k = some op) (h : Memory)
    (record : Iteration.Record) :
    IteratorTrace.start h record none m arg k =
      some (.normal (.object (create .main h record op).1),(create .main h record op).2) := by
  unfold operation at ok
  split at ok <;> cases ok <;> rfl

def enter (base : Hooks Cell) (r : Side) (path : Path) (b : Bound) (h : Memory) (i : ObjectId) :
    Option (ObjectId × Memory) := do
  guard (method h r b.row.method i path)
  let (.normal (k,record),t) ← Iteration.Guard.enter (context (hooks base b)) .fixed
    (required b.row.method) h b.arg (.object i) | none
  guard (!(data t).invalid)
  let op ← operation b.row.method b.arg k
  return create r t record op

def Enter (base : Hooks Cell) (r : Side) (path : Path) (b : Bound) (h : Memory) (i j : ObjectId)
    (u : Memory) :=
  MethodRead h r b.row.method i path ∧ b.row.method.suspends = true ∧
  ∃ k record t op, Entered (context (hooks base b)) .fixed (required b.row.method) h b.arg
    (.object i) (.normal (k,record),t) ∧ (data t).invalid = false ∧
    operation b.row.method b.arg k = some op ∧ create r t record op = (j,u) ∧
    t.node j = none ∧ u.node j = some (shell r) ∧
    (data u).frames.lookup j = some (opening record op)

theorem entered {base r path b h i j u} (ok : enter base r path b h i = some (j,u)) :
    Enter base r path b h i j u := by
  obtain ⟨_,m,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,t⟩,run,more⟩ := Assign.bind_some_iff.mp more
  cases tag with
  | normal pair =>
    cases pair with
    | mk k record =>
      obtain ⟨_,valid,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨op,hit,eq⟩ := Assign.bind_some_iff.mp more
      have e : create r t record op = (j,u) := Option.some.inj eq
      exact ⟨method_read (guarded m),lazy hit,k,record,t,op,Iteration.Guard.enter_iff.mp run,
        IteratorTrace.false_of_guard valid,hit,e,creation e⟩
  | _ => cases more

end JsProof.Test262.IteratorGuest
