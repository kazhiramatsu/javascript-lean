import FlowIntrinsicPresenceProbe
import Test262OwnCheck

/-!
Small heap instructions shared by construction, declarations, and
queries. Unsupported reads or writes have no normal continuation.
All assignments preserve the exact state produced by the operation,
including the closure table, fresh symbols, and callback log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

abbrev Op (A : Type) := Code OwnCheck.Context A

def fetch (read : State → Option A) : Op A :=
  .read fun h =>
    match read h with
    | some a => .done a
    | none => .blocked "unavailable own-property input"

theorem fetch_iff {read : State → Option A} :
    Runs sys (fetch read) s a t ↔ read s = some a ∧ s = t := by
  rw [fetch,Runs.read_iff]
  cases read s with
  | some x => rw [Runs.done_iff,Option.some.injEq]
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

theorem fetched {read : State → Option A} {next : A → Op B} :
    Runs sys ((fetch read).bind next) s b t ↔
      ∃ a, read s = some a ∧ Runs sys (next a) s b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨seen,rfl⟩ := fetch_iff.mp first
    exact ⟨_,seen,last⟩
  · rintro ⟨_,seen,last⟩
    exact ⟨_,_,fetch_iff.mpr ⟨seen,rfl⟩,last⟩

def change (write : State → Option State) : Op Unit :=
  (fetch write).bind fun t => .write t (.done ())

theorem changed {write : State → Option State} :
    Runs sys (change write) s () t ↔ write s = some t := by
  rw [change,fetched]
  constructor
  · rintro ⟨_,ok,run⟩
    cases run with | write tail => cases tail; exact ok
  · exact fun ok => ⟨_,ok,.write .done⟩

def create (alloc : State → A × State) : Op A :=
  .read fun s =>
    let (a,t) := alloc s
    .write t (.done a)

theorem created {alloc : State → A × State} :
    Runs sys (create alloc) s a t ↔ alloc s = (a,t) := by
  rw [create,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact ⟨fun ⟨x,y⟩ => Prod.ext x y,fun eq =>
    ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩⟩

theorem allocated {alloc : State → A × State} {next : A → Op B} :
    Runs sys ((create alloc).bind next) s b t ↔
      Runs sys (next (alloc s).1) (alloc s).2 b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    rw [created.mp first]
    exact last
  · exact fun last => ⟨_,_,created.mpr rfl,last⟩

def event (e : OwnCheck.Event) : Op Unit := change fun s => some (emit s e)

theorem event_iff {e : OwnCheck.Event} :
    Runs sys (event e) s () t ↔ t = emit s e := by
  rw [event,changed,Option.some.injEq,eq_comm]

end JsProof.Test262.OwnCheckComposition
