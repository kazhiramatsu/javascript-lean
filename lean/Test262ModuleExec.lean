import Test262ModuleLink
import Test262ModuleAwait

/-!
Module evaluation for a root with a finite list of distinct leaf
dependencies. A single asynchronous dependency may delay the root.
Multiple static dependencies are synchronous. In this fragment there
is no concurrent sibling that could change the observed first failure.
An awaited dynamic import is linked on demand. Unsupported code has
no transition. It can occur after an abrupt completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules
open JsProof.Test262.Runtime

inductive Event where
  | started (name : String)
  | dynamic (name : String)
  | reaction (job : Await.Job)
  | thrown (e : Error)
  deriving Repr, DecidableEq

structure Result where
  trace : List Event
  error : Option Error
  deriving Repr, DecidableEq

inductive Op where
  | start (name : String)
  | blocked
  | raise (e : Error)
  | awaitResult (reason : Option Error)
  | awaitThen (e : Error)
  | dynamic (request : Request)
  deriving Repr, DecidableEq

def lower (m : Record) : List Action → List Op
  | [] => []
  | .pure :: rest => lower m rest
  | .raise e :: rest => .raise e :: lower m rest
  | .read x :: rest =>
    let found := m.locals.contains x || m.imported.contains x
    (if fresh x && !found then .raise .reference else .blocked) :: lower m rest
  | .rejected x e :: .awaitLocal y :: rest =>
    (if x = y then .awaitResult (some e) else .blocked) :: lower m rest
  | .awaitValue :: rest => .awaitResult none :: lower m rest
  | .awaitFailure e :: rest => .awaitResult (some e) :: lower m rest
  | .awaitReaction e :: rest => .awaitThen e :: lower m rest
  | .awaitImport request :: rest => .dynamic request :: lower m rest
  | _ :: rest => .blocked :: lower m rest

def asynchronous : Action → Bool
  | .awaitLocal _ | .awaitValue | .awaitFailure _ | .awaitReaction _ | .awaitImport _ => true
  | _ => false

def dynamic : Action → Bool
  | .awaitImport _ => true
  | _ => false

def leaf (db : Table) (r : Request) (allowAsync : Bool) : Option (List Op) := do
  guard (!r.deferred && r.format == .javascript)
  let m ← fetch db r.name
  guard (m.requests.isEmpty && !m.code.any dynamic && (allowAsync || !m.code.any asynchronous))
  return .start r.name :: lower m m.code

def schedule (db : Table) (entry : String) : Option (List Op) := do
  let root ← fetch db entry
  guard (distinct (entry :: requests root))
  guard ((root.code.filter dynamic).length ≤ 1)
  guard (!root.code.any dynamic || root.requests.isEmpty)
  let earlier ← root.requests.mapM (fun r => leaf db r (root.requests.length == 1))
  return earlier.flatten ++ .start entry :: lower root root.code

abbrev Host := Request → Option Result

def settle (events : List Event) (r : Await.Result) : Result :=
  ⟨events ++ r.jobLog.map Event.reaction, r.error⟩

def perform (host : Host) : Op → Option Result
  | .start name => some ⟨[.started name], none⟩
  | .blocked => none
  | .raise e => some ⟨[.thrown e], some e⟩
  | .awaitResult reason => (Await.wait (Await.immediate reason)).map (settle [])
  | .awaitThen e => (Await.wait (Await.chained e)).map (settle [])
  | .dynamic r => do
    let child ← host r
    let resume ← Await.wait (Await.immediate child.error)
    return settle (.dynamic r.name :: child.trace) resume

def prepend (trace : List Event) (result : Result) : Result :=
  { result with trace := trace ++ result.trace }

def execute (host : Host) : List Op → Option Result
  | [] => some ⟨[], none⟩
  | op :: rest =>
    match perform host op with
    | none => none
    | some ⟨events, some e⟩ => some ⟨events, some e⟩
    | some ⟨events, none⟩ => (execute host rest).map (prepend events)

inductive Executes (host : Host) : List Op → Result → Prop where
  | done : Executes host [] ⟨[], none⟩
  | stop : perform host op = some ⟨events, some e⟩ → Executes host (op :: rest) ⟨events, some e⟩
  | next : perform host op = some ⟨events, none⟩ → Executes host rest r →
      Executes host (op :: rest) (prepend events r)

theorem Executes.run {host ops result} (h : Executes host ops result) :
    execute host ops = some result := by
  induction h with
  | done => rfl
  | stop first => rw [execute, first]
  | next first _ ih => rw [execute, first]; exact congrArg (Option.map _) ih

theorem execute_iff {host ops result} : execute host ops = some result ↔ Executes host ops result := by
  refine ⟨fun h => ?_, Executes.run⟩
  induction ops generalizing result with
  | nil => cases h; exact .done
  | cons op rest ih =>
    rw [execute] at h
    cases step : perform host op with
    | none => rw [step] at h; cases h
    | some first =>
      rw [step] at h
      obtain ⟨trace, _ | e⟩ := first
      · change Option.map (prepend trace) (execute host rest) = some result at h
        cases more : execute host rest with
        | none => rw [more] at h; cases h
        | some r =>
          rw [more] at h
          cases h
          exact .next step (ih more)
      · cases h; exact .stop step

theorem Executes.unique {host ops a b} (ha : Executes host ops a) (hb : Executes host ops b) :
    a = b := Option.some.inj (ha.run.symm.trans hb.run)

theorem first_failure (host : Host) (e : Error) (rest : List Op) :
    Executes host (.raise e :: rest) ⟨[.thrown e], some e⟩ := .stop rfl

theorem awaited_failure (host : Host) (e : Error) (rest : List Op) :
    Executes host (.awaitThen e :: rest)
      ⟨[.reaction (.callback 1 e), .reaction (.assimilate 1 2), .reaction (.forward 1),
        .reaction .resume], some e⟩ := .stop rfl

theorem dynamic_rejection {host : Host} {request : Request} {events : List Event} {e : Error}
    (child : host request = some ⟨events,some e⟩) (rest : List Op) :
    Executes host (.dynamic request :: rest)
      ⟨.dynamic request.name :: (events ++ [.reaction .resume]), some e⟩ := by
  apply Executes.stop
  rw [perform, child]
  rfl

def importModule (db : Table) (entry : String) (r : Request) : Option Result :=
  if entry = r.name then none else
  match link db r.name with
  | some .ready =>
    match leaf db r true with
    | some code => execute (fun _ => none) code
    | none => none
  | _ => none

theorem imported {db entry request result} (h : importModule db entry request = some result) :
    Links db request.name .ready ∧
      ∃ code, leaf db request true = some code ∧ Executes (fun _ => none) code result := by
  unfold importModule at h
  split at h
  · cases h
  · cases linked : link db request.name with
    | none => rw [linked] at h; cases h
    | some outcome =>
      rw [linked] at h
      cases outcome with
      | ready =>
        cases body : leaf db request true with
        | none => simp only [body, reduceCtorEq] at h
        | some code =>
          simp only [body] at h
          exact ⟨link_sound linked, code, rfl, execute_iff.mp h⟩
      | _ => cases h

end JsProof.Test262.Modules
