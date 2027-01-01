import FlowAsyncForbiddenPorts

/-!
Scope and arithmetic checks precede invocation. A generator installs
a suspended frame until next. A plain async function enters immediately.
A missing receiver or a request on the wrong phase cannot proceed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

variable {A B : Type} {s t : State} {a : A} {p : AsyncForbidden.Program} {h : Own}

def insist (b : Bool) (next : Code A) : Code A :=
  if b then next else .blocked "restricted function scope or range"

theorem insist_iff {b : Bool} {next : Code A} :
    Runs machine (insist b next) s a t ↔ b = true ∧ Runs machine next s a t := by
  cases b with
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | true => exact ⟨fun run => ⟨rfl,run⟩,And.right⟩

def fetch (value : Option B) (k : B → Code A) : Code A :=
  match value with
  | some v => k v
  | none => .blocked "restricted function operation"

theorem fetch_iff {o : Option B} {k : B → Code A} :
    Runs machine (fetch o k) s a t ↔ ∃ v, o = some v ∧ Runs machine (k v) s a t := by
  cases o with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => (by cases bad)⟩
  | some x =>
    refine ⟨fun run => ⟨x,rfl,run⟩,?_⟩
    rintro ⟨_,eq,run⟩; cases eq; exact run

def install (s : State) (f : Frame) : State :=
  {s with phase := some f.phase,helper := {s.helper with count := f.count}}

def call (p : AsyncForbidden.Program) : Code Unit :=
  .read fun s => fetch p.callFrame fun f => .write (install s f) (.done ())

def activate (next : Bool) : Code Unit :=
  .read fun s => fetch s.phase fun phase =>
    fetch (AsyncForbidden.activate next ⟨phase,s.helper.count⟩) fun f =>
    .write (install s f) (.done ())

def enter (p : AsyncForbidden.Program) : Code Unit :=
  insist p.scoped <| insist (decide (p.initial < 9007199254740991)) <|
    insist (decide (p.final ≤ 2^53)) <|
    (call p).bind fun _ => activate p.call.next

def initial (p : AsyncForbidden.Program) (h : Own) : State := ⟨⟨h,p.initial⟩,none,⟨{},[]⟩⟩
def active (p : AsyncForbidden.Program) (h : Own) : State :=
  {initial p h with phase := some .executing}

theorem call_iff : Runs machine (call p) s () t ↔
    ∃ f, p.callFrame = some f ∧ install s f = t := by
  rw [call,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨_,found,run⟩; cases Runs.write_iff.mp run; exact ⟨_,found,rfl⟩
  · rintro ⟨_,found,rfl⟩; exact ⟨_,found,.write .done⟩

theorem activate_iff {next : Bool} {f : Frame} :
    Runs machine (activate next) (install s f) () t ↔
      ∃ u, AsyncForbidden.activate next f = some u ∧ install s u = t := by
  rw [activate,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨_,eq,run⟩
    cases eq
    obtain ⟨_,hit,last⟩ := fetch_iff.mp run
    cases Runs.write_iff.mp last
    exact ⟨_,hit,rfl⟩
  · rintro ⟨_,hit,rfl⟩; exact ⟨_,rfl,fetch_iff.mpr ⟨_,hit,.write .done⟩⟩

theorem selected {next gen : Bool} {n : Nat} {u : Frame} :
    AsyncForbidden.activate next ⟨if gen then .suspendedStart else .executing,n⟩ = some u ↔
    next = gen ∧ u = ⟨.executing,n⟩ := by
  constructor
  · intro ok; cases next <;> cases gen <;> cases ok <;> exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; cases next <;> rfl

theorem enter_iff : Runs machine (enter p) (initial p h) () t ↔ Safe p ∧ t = active p h := by
  rw [enter,insist_iff,insist_iff,insist_iff,Runs.bind_iff]
  constructor
  · rintro ⟨bindings,bound,limit,⟨⟩,_,asked,resumed⟩
    obtain ⟨_,called,rfl⟩ := call_iff.mp asked
    obtain ⟨u,hit,rfl⟩ := activate_iff.mp resumed
    rw [AsyncForbidden.Program.callFrame] at called
    split at called
    · rename_i receiver
      cases called
      obtain ⟨kind,rfl⟩ := selected.mp hit
      exact ⟨⟨bindings,receiver,kind,of_decide_eq_true bound,of_decide_eq_true limit⟩,rfl⟩
    · cases called
  · rintro ⟨safe,rfl⟩
    exact ⟨safe.bindings,decide_eq_true safe.bound,decide_eq_true safe.expected,(),_,
      call_iff.mpr ⟨_,safe.entry.1,rfl⟩,activate_iff.mpr ⟨_,selected.mpr ⟨safe.kind,rfl⟩,rfl⟩⟩

end JsProof.Test262.AsyncForbiddenComposition
