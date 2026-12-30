import Test262AsyncSelfThrowObserve

/-!
Every await registers a continuation, including the extra caller await in checkRejects. The first segment runs before asyncTest installs its listener. The final listener calls the real host with zero arguments only upon fulfillment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)

def proceed (strict : Bool) (outer : Nat) (items : List Trial) (s : State) : Option State := do
  match items with
  | [] => settle outer void s
  | trial::more =>
    let (nested,s) := if trial.check = .helper then
        let (i,t) := reserve s
        (some i,t)
      else (none,s)
    -- A reset is required by the reader between adjacent catch probes.
    let h := if trial.check = .success then s.world
      else AsyncSelf.bind "caught" (flag false) s.world
    let p ← launch strict trial.request {s with world := h}
    let t ← subscribe p.slot (.observed outer nested trial.check p.argument more) p.state
    match nested with
    | some n => subscribe n (.resume outer more) t
    | none => pure t

def begin (strict : Bool) (p : Program) : Option (Nat × State) := do
  let world ← setup strict p.scope
  guard (fetch strict "$DONE" world = some (.object 43))
  let (outer,s) := reserve (α := Label) {world}
  let t ← proceed strict outer p.items s
  let (unused,u) := reserve t
  let start ← subscribe outer (.done unused) u
  pure (unused,start)

def resume (strict : Bool) : Reaction Label := fun k r s => do
  match k with
  | .observed outer nested check arg rest =>
    let t ← observe strict check arg r s
    match nested with
    | none => proceed strict outer rest t
    | some n => settle n void t
  | .resume outer rest =>
    guard (r = void)
    proceed strict outer rest s
  | .done unused =>
    guard (r = void)
    guard (fetch strict "$DONE" s.world = some (.object 43))
    settle unused void {s with host := s.host ++ [[]]}
  | _ => transfer strict s k r

def done (unused : Nat) (s : State) : Option Unit := do
  guard (s.host = [[]])
  guard (s.jobs.unhandled = [])
  match ← s.jobs.lookup unused with
  | .settled r => guard (r = void)
  | _ => none

def run (strict : Bool) (p : Program) : Option State := do
  guard (p.items.isEmpty = false)
  let (unused,s) ← begin strict p
  let t ← drain (resume strict) (6*p.items.length+1) s
  done unused t
  guard (t.calls.length = p.items.length)
  pure t

def Execution (strict : Bool) (t : State) (p : Program) : Prop :=
  p.items.isEmpty = false ∧ ∃ i s, begin strict p = some (i,s) ∧
    Fifo (resume strict) s t ∧ t.jobs.lookup i = some (.settled void) ∧
    t.host = [[]] ∧ t.jobs.unhandled = [] ∧ t.calls.length = p.items.length

theorem executed {strict p t} (ok : run strict p = some t) : Execution strict t p := by
  obtain ⟨_,nonempty,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,s⟩,started,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,q,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,complete,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,size,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,called,rest⟩ := Assign.bind_some_iff.mp complete
  obtain ⟨_,handled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨status,found,ready⟩ := Assign.bind_some_iff.mp rest
  cases last
  refine ⟨gate.mp nonempty,i,s,started,AsyncSelfDone.drained q,?_,gate.mp called,
    gate.mp handled,gate.mp size⟩
  cases status with
  | pending => cases ready
  | settled r => cases gate.mp ready; exact found

def Runs (realm : Bool) (p : Program) := decide (p.scope = .realm) = realm ∧
  ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p

def approved (realm : Bool) (p : Program) :=
  decide (decide (p.scope = .realm) = realm) && ((run false p).isSome && (run true p).isSome)

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {realm p} : approved realm p = true ↔ Runs realm p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  exact ⟨fun ⟨a,f,t⟩ => ⟨a,fun s => by cases s;exact complete.mp f;exact complete.mp t⟩,
    fun ⟨a,ok⟩ => ⟨a,complete.mpr (ok false),complete.mpr (ok true)⟩⟩

theorem observed {realm p} (ok : Runs realm p) (strict : Bool) :
    ∃ t, run strict p = some t ∧ t.host = [[]] ∧ t.calls.length = p.items.length ∧
      t.jobs.queue = [] ∧ t.jobs.unhandled = [] := by
  obtain ⟨t,eq,_,_,_,_,trace,_,host,handled,n⟩ := ok.2 strict
  exact ⟨t,eq,host,n,trace.consumed,handled⟩

end JsProof.Test262.AsyncSelfThrow
