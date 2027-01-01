import Test262ClassReturnBase
import FlowEffect

/-! State primitives for a constructor activation, including the mutable
    receiver, the outer bindings, and the ordered observer history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

abbrev Task := Flow.Plan State Parent ObjectId
abbrev Status := Task Derived.Exit

variable {α β : Type} {sys : Flow.System State Parent ObjectId}
  {s t : State} {a : α} {b : β}

def update (f : State → State) : Task Unit := .read fun s => .write (f s) (.done ())

theorem update_iff {f : State → State} : Runs sys (update f) s () t ↔ f s = t := by
  rw [update,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact ⟨fun run => run.2,fun eq => ⟨rfl,eq⟩⟩

theorem update_bind {f : State → State} {k : Unit → Task α} :
    Runs sys ((update f).bind k) s a t ↔ Runs sys (k ()) (f s) a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,one,last⟩
    cases update_iff.mp one
    exact last
  · exact fun ran => ⟨(),_,update_iff.mpr rfl,ran⟩

def record (e : Event) : Task Unit := update fun s => s.note e

def fetch (f : State → Option α) (k : α → Task β) : Task β :=
  .read fun s =>
    match f s with
    | some x => k x
    | none => .blocked "missing constructor operand"

theorem fetch_iff {f : State → Option α} {k : α → Task β} :
    Runs sys (fetch f k) s b t ↔ ∃ x, f s = some x ∧ Runs sys (k x) s b t := by
  rw [fetch,Runs.read_iff]
  cases f s with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,absent,_⟩ => by cases absent⟩
  | some v => exact ⟨fun ran => ⟨v,rfl,ran⟩,fun ⟨_,eq,ran⟩ => by cases eq; exact ran⟩

def allocate (o : Object) : Task ObjectId :=
  .read fun s =>
    let (i,h) := s.env.h.allocate o
    .write (s.withHeap h) (.done i)

theorem allocate_bind {o : Object} {k : ObjectId → Task α} :
    Runs sys ((allocate o).bind k) s a t ↔
      Runs sys (k (s.env.h.allocate o).1) (s.withHeap (s.env.h.allocate o).2) a t := by
  rw [allocate,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    rw [Runs.read_iff,Runs.write_iff] at first
    cases first
    exact rest
  · exact fun more => ⟨_,_,.read (.write .done),more⟩

def define (id : ObjectId) (name : String) (v : JSVal) : Task Unit :=
  fetch (fun s => Classes.define s.env.h id name (.fresh v)) fun h =>
    update fun s => s.withHeap h

theorem define_iff {id : ObjectId} {name : String} {v : JSVal} :
    Runs sys (define id name v) s () t ↔
      ∃ h, Classes.define s.env.h id name (.fresh v) = some h ∧ s.withHeap h = t := by
  rw [define,fetch_iff]
  exact ⟨fun ⟨_,ok,last⟩ => ⟨_,ok,update_iff.mp last⟩,
    fun ⟨_,ok,eq⟩ => ⟨_,ok,update_iff.mpr eq⟩⟩

def increment (name : String) : Task Nat :=
  fetch (fun s => s.variable name) fun
    | .counter n =>
      if n < 9007199254740991 then
        (update (fun s => s.write name (.counter (n+1)))).bind fun _ =>
        (record (.increment name (n+1))).bind fun _ => .done (n+1)
      else .blocked "inexact counter increment"
    | _ => .blocked "expected a counter"

theorem increment_iff (name : String) :
    Implements sys (increment name) (fun s => s.increment name) := by
  intro s n t
  dsimp only [increment,fetch,State.increment]
  rw [Runs.read_iff]
  cases s.variable name with
  | none => exact Implements.blocked _
  | some cell =>
    cases cell with
    | counter v =>
      dsimp only [guard]
      split
      · rw [update_bind,record,update_bind]
        exact Implements.done _
      · exact Implements.blocked _
    | _ => exact Implements.blocked _

def compare (x y : JSVal) : Task Unit :=
  if Properties.same x y then record (.same x y) else .blocked "value mismatch"

theorem compare_iff {x y : JSVal} :
    Runs sys (compare x y) s () t ↔ s.compare x y = some t := by
  rw [compare,State.compare]
  split
  · rw [record,update_iff,Option.some.injEq]
  · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

def expect (why : Why) (e : ErrorKind) : Task Unit :=
  .read fun s =>
    if why.kind s.env.h = some e then record (.throws e why)
    else .blocked "exception kind mismatch"

theorem expect_iff {why : Why} {e : ErrorKind} :
    Runs sys (expect why e) s () t ↔ s.expected why e = some t := by
  rw [expect,Runs.read_iff,State.expected]
  split
  · rw [record,update_iff,Option.some.injEq]
  · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

end JsProof.Test262.Classes.ReturnFlow
