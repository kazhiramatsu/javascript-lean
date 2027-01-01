import FlowClassInitialize

/-!
Build independent links for the constructor and its prototype. A method
gets its identity before it is published. Fields are queued in source
order and run in a later phase.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

variable {α β : Type}

theorem allocate_step {f : Store → α × Store} {why : String} {k : α → ProgramStep β}
    {s t : Store} {b : β} :
    Runs machine ((.action (fun h => some (f h)) why : ProgramStep α).bind k) s b t ↔
      Runs machine (k (f s).1) (f s).2 b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,step,ok⟩
    rw [Runs.action_iff,Option.some.injEq,pair_iff] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ok
  · exact fun ok => ⟨_,_,Runs.action_iff.mpr rfl,ok⟩

def commit (f : Store → Option Store) (v : α) : ProgramStep α :=
  .read fun h => choose (f h) fun t => .write t (.done v)

theorem commit_iff (f : Store → Option Store) (v : α) :
    Implements machine (commit f v) (fun h => do let t ← f h; return (v,t)) := by
  intro h out t
  dsimp only [commit]
  rw [Runs.read_iff]
  cases f h with
  | none => exact Implements.blocked _
  | some u => rw [choose,Runs.write_iff]; exact Implements.done _

theorem commit_bind {f : Store → Option Store} {v : α} {k : α → ProgramStep β}
    {s t : Store} {b : β} :
    Runs machine ((commit f v).bind k) s b t ↔
      ∃ u, f s = some u ∧ Runs machine (k v) u b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    rw [commit,Runs.read_iff,choose_iff] at first
    obtain ⟨u,eq,head⟩ := first
    rw [Runs.write_iff,Runs.done_iff] at head
    obtain ⟨rfl,rfl⟩ := head
    exact ⟨_,eq,rest⟩
  · rintro ⟨u,ok,rest⟩
    refine ⟨v,u,?_,rest⟩
    rw [commit,Runs.read_iff,ok,choose,Runs.write_iff]
    exact .done ..

theorem then_iff {x : ProgramStep α} {k : α → ProgramStep β}
    {f : Flow.Effect.Step Store α} {g : α → Flow.Effect.Step Store β}
    (first : Implements machine x f) (rest : ∀ a, Implements machine (k a) (g a)) :
    Implements machine (x.bind k)
      (fun h => do let (a,u) ← f h; g a u) := by
  intro s a t
  rw [Implements.bind first rest,Flow.Effect.sequence]
  dsimp only
  cases f s <;> rfl

def publish (l : Layout) (isStatic : Bool) (name : String) (i : ObjectId) : ProgramStep Layout :=
  commit (fun h => define h (if isStatic then l.ctor else l.proto)
    name (.data (.object i) true false true)) l

def place (l : Layout) (isStatic : Bool) (name : String) (i : ObjectId)
    (slot : Option Slot) : ProgramStep Layout :=
  match slot with
  | none => publish l isStatic name i
  | some s =>
    let target := if isStatic then l.perClass else l.perInstance
    choose (mergeSlot name s target.methods)
      (fun methods => .done (l.update isStatic (fun p => {p with methods})))

def add (l : Layout) (e : Element) : ProgramStep Layout :=
  match e.member with
  | .field field =>
    .done (l.update e.isStatic (fun p => {p with fields := p.fields ++ [field]}))
  | .generator name b =>
    (.action (fun h => some (allocateGenerator l.ctor b h)) "allocate generator" : ProgramStep _).bind
      (publish l e.isStatic name)
  | .method name kind b =>
    (.action (fun h => some (allocateCode l.ctor b h)) "allocate method" : ProgramStep _).bind
      (fun i => place l e.isStatic name i (match kind with
        | .ordinary => none
        | .hidden => some (.method i)
        | .getter => some (.getter i)
        | .setter => some (.setter i)))

theorem add_iff (l : Layout) (e : Element) :
    Implements machine (add l e) (fun h => l.add h e) := by
  intro h out t
  dsimp only [add,Layout.add]
  cases e.member with
  | field => exact Implements.done _
  | generator name b =>
    rw [allocate_step]
    exact commit_iff _ _
  | method name kind b =>
    let a := allocateCode l.ctor b h
    rw [allocate_step]
    have privateSlot (s : Slot) :
        Runs machine (place l e.isStatic name a.1 (some s)) a.2 out t ↔
          (do let ms ← mergeSlot name s (if e.isStatic then l.perClass else l.perInstance).methods
              return (l.update e.isStatic (fun p => {p with methods := ms}),a.2)) = some (out,t) := by
      dsimp only [place]
      cases mergeSlot name s (if e.isStatic then l.perClass else l.perInstance).methods with
      | none => exact Implements.blocked _
      | some ms => exact Implements.done _
    cases kind with
    | ordinary => exact commit_iff _ _
    | hidden | getter | setter => exact privateSlot _

def build (l : Layout) : List Element → ProgramStep Layout
  | [] => .done l
  | e::es => (add l e).bind (fun next => build next es)

theorem build_iff (l : Layout) (es : List Element) :
    Implements machine (build l es) (fun h => l.build h es) := by
  induction es generalizing l with
  | nil => exact Implements.done _
  | cons e es ih => exact then_iff (add_iff l e) ih

def connect (parent : Option Installed) : ProgramStep Layout :=
  (allocate (parent.map Installed.ctor)).bind fun ctor =>
  (allocate (parent.map Installed.proto)).bind fun proto =>
  (commit (fun h => define h ctor "prototype" (.data (.object proto) false false false)) ()).bind
    fun _ => commit (fun h => define h proto "constructor" (.data (.object ctor) true false true))
      (Layout.start ctor proto)

theorem connect_iff (parent : Option Installed) :
    Implements machine (connect parent) (fun h => links h parent) := by
  intro h out t
  rw [connect,allocate,allocate_step,allocate,allocate_step,commit_bind]
  dsimp only [links]
  let a := h.allocate {prototype := parent.map Installed.ctor}
  let b := a.2.allocate {prototype := parent.map Installed.proto}
  cases define b.2 a.1 "prototype" (.data (.object b.1) false false false) with
  | none => exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
  | some u =>
    constructor
    · rintro ⟨_,eq,rest⟩; cases eq; exact (commit_iff _ _).mp rest
    · exact fun ok => ⟨_,rfl,(commit_iff _ _).mpr ok⟩

end JsProof.Test262.Classes.ClassFlow
