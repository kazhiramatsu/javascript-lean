import FlowLinearAsk
import FlowLinearGuard
import Test262TypedArrayUpdateObserve

/-! A numeric key checks the typed witness before the byte read. An
ordinary capture in the general update model follows its own heap
instead. A missing descriptor differs from an unsupported key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexComposition
open TypedArrayIndex
open Objects (Descriptor Key Heap Object)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect sequence expansion fetch)
open Flow.Linear.Query (eval)
open TypedArrayFamily (Features Factory Visits visits_iff)
variable {a : Snapshot} {key : Key} {d : Option Descriptor} {q : Query}

def descriptor (a : Snapshot) (n : Values.Number) : Flow.Linear.Query.Op (Option Descriptor) :=
  match locate a.record n with
  | .hit i =>
    .read fun _ =>
      let raw := (a.span i).read a.bytes
      let v := (TypedArrayResize.format a.record.view.element).decode raw
      .done (some (.fresh v))
  | _ => .done none

theorem descriptor_eq (a : Snapshot) (n : Values.Number) :
    eval (descriptor a n) = some (a.descriptor n) := by
  rw [descriptor,Snapshot.descriptor]
  cases locate a.record n <;> rfl

def own {S : Type} (a : Snapshot) (h : Heap S) (k : Key) :
    Flow.Linear.Query.Op (Option Descriptor) :=
  fetch (route k) fun kind =>
    match kind with
    | .numeric index => descriptor a index
    | .ordinary => fetch (h.node a.record.id) fun obj => .done (obj.own k)

theorem own_eq {S : Type} (a : Snapshot) (h : Heap S) (k : Key) :
    eval (own a h k) = TypedArrayIndex.inspect a h k := by
  rw [own,Flow.Linear.Query.lookup,TypedArrayIndex.inspect]
  cases route k with
  | none => rfl
  | some tag =>
    cases tag with
    | numeric n => exact descriptor_eq a n
    | ordinary =>
      dsimp only [Option.bind,Bind.bind]
      rw [Flow.Linear.Query.lookup]
      cases h.node a.record.id <;> rfl

theorem own_iff {S : Type} {h : Heap S} :
    eval (own a h key) = some d ↔ Own a h key d := by
  rw [own_eq,TypedArrayIndex.own_iff]

def query (a : Snapshot) (q : Query) : Flow.Linear.Query.Op Unit :=
  fetch (TypedArrayUpdate.numeric q.key) fun n =>
    (descriptor a n).bind fun d =>
      fetch (observed q.access d) fun value =>
        Flow.Linear.require (value = .primitive q.expected) (.done ())

theorem query_iff : eval (query a q) = some () ↔ Answers a q := by
  rw [query,Flow.Linear.Query.lookup]
  constructor
  · intro ran
    obtain ⟨n,route,rest⟩ := Objects.Assign.bind_some_iff.mp ran
    rw [Flow.Linear.Query.bind,descriptor_eq] at rest
    dsimp only [Option.bind,Bind.bind] at rest
    rw [Flow.Linear.Query.lookup] at rest
    obtain ⟨value,got,check⟩ := Objects.Assign.bind_some_iff.mp rest
    have ok := Flow.Linear.require_iff.mp (Flow.VM.execution_iff.mp
      (Flow.Linear.Query.trace.mpr check))
    rw [ok.1] at got
    have numeric := TypedArrayUpdate.numeric_iff.mp route
    exact ⟨n,numeric,got,no_lookup numeric _⟩
  · rintro ⟨n,tag,got,_⟩
    rw [TypedArrayUpdate.numeric_iff.mpr tag]
    dsimp only [Option.bind,Bind.bind]
    rw [Flow.Linear.Query.bind,descriptor_eq]
    dsimp only [Option.bind,Bind.bind]
    rw [Flow.Linear.Query.lookup,got]
    exact Flow.Linear.Query.trace.mp (Flow.VM.execution_iff.mpr
      (Flow.Linear.require_iff.mpr ⟨rfl,.done⟩))

end JsProof.Test262.TypedArrayIndexComposition
