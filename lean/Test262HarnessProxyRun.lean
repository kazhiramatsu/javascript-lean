import Test262HarnessProxyTable

/-!
Each probe enters an independent local variable environment and keeps the heap from the previous invocation. A normal return in the throwing client sets failedToThrow, a catch in the success client sets threw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessProxy
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

/-- For empty overrides the operator compares actual object identity.
The implicit receiver is the new handler for every selected property. -/
def resolveCall (s : Setup) (h : World) (p : Probe) : Option Slot := do
  let slot ← lookup p.trap s.table
  guard (property h (.object s.receiver) p.trap = some (.object slot.fn))
  guard (¬ p.success ∨ property h (.object s.input) p.trap = some (.object slot.fn))
  pure slot

theorem identified {s h p slot} (ok : resolveCall s h p = some slot) :
    lookup p.trap s.table = some slot ∧
    property h (.object s.receiver) p.trap = some (.object slot.fn) ∧
    (p.success → property h (.object s.input) p.trap = some (.object slot.fn)) := by
  obtain ⟨x,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,assigned,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨found,gate.mp same,fun yes => (gate.mp assigned).resolve_left (fun no => no yes)⟩

abbrev Local := World × Bool
abbrev Act := TryFlow.Action Local V

def invoke (success : Bool) (code : Closure) : Act := fun (h,_) => do
  match code with
  | .empty => pure (.normal (some (if success then .undef else flag true)),(h,!success))
  | .fail msg =>
    guard (property h (.object 2) "thrower" = some (.object 24))
    let (.thrown error,t) ← HarnessSelf.failWith (ascii msg) h | none
    pure (.thrown error,(t,false))

def caught (success : Bool) : TryFlow.Handler Local V := fun _ (h,_) =>
  some (.normal (if success then some (flag true) else none),(h,success))

def attempt (success : Bool) (code : Closure) (h : World) :=
  TryFlow.run .undef (invoke success code) (some (caught success)) none (h,false)

theorem normal (b h) :
    attempt b .empty h =
      some (.normal (some (if b then .undef else flag true)),(h,!b)) := by cases b <;> rfl

theorem abrupt {msg h t e} (b : Bool)
    (fn : property h (.object 2) "thrower" = some (.object 24))
    (err : HarnessSelf.failWith (ascii msg) h = some (.thrown e,t)) :
    attempt b (.fail msg) h =
      some (.normal (some (if b then flag true else .undef)),(t,b)) := by
  have step : invoke b (.fail msg) (h,false) = some (.thrown e,(t,false)) := by
    rw [invoke,guard,ite_eq_left fn]
    change (HarnessSelf.failWith (ascii msg) h >>= _) = _
    rw [err];rfl
  rw [attempt,TryFlow.run,step]
  cases b <;> rfl

def probe (s : Setup) (h : World) (p : Probe) : Option World := do
  let slot ← resolveCall s h p
  let (.normal _,(t,false)) ← attempt p.success slot.code h | none
  pure t

def Probed (s : Setup) (h : World) (p : Probe) (t : World) :=
  ∃ slot out, resolveCall s h p = some slot ∧
    TryFlow.Execution .undef (invoke p.success slot.code) (some (caught p.success)) none
      (h,false) (.normal out,(t,false))

theorem probed {s h p t} (ok : probe s h p = some t) : Probed s h p t := by
  obtain ⟨slot,find,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,u,b⟩,run,eq⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases eq;done
  cases b <;> cases eq
  exact ⟨slot,_,find,TryFlow.run_iff.mp run⟩

def loop (s : Setup) (h : World) : List Probe → Option World
  | [] => some h
  | p::ps => do loop s (← probe s h p) ps

inductive Trace (s : Setup) : World → List Probe → World → Prop where
  | nil : Trace s h [] h
  | cons (tested : Probed s h p t) (rest : Trace s t ps u) : Trace s h (p::ps) u

theorem trace {s h ps u} (ok : loop s h ps = some u) : Trace s h ps u := by
  induction ps generalizing h with
  | nil => cases ok;exact .nil
  | cons p ps ih =>
    obtain ⟨_,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (probed step) (ih rest)

def run (strict : Bool) (p : Program) : Option World := do
  guard (p.checks ≠ [])
  let (s,h) ← prepare strict p.overrides
  loop s h p.checks

def Execution (strict : Bool) (u : World) (p : Program) :=
  p.checks ≠ [] ∧ ∃ s h, prepare strict p.overrides = some (s,h) ∧ Trace s h p.checks u

theorem executed {strict p u} (ok : run strict p = some u) : Execution strict u p := by
  obtain ⟨_,present,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨s,h⟩,init,steps⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp present,s,h,init,trace steps⟩

def Runs (p : Program) := ∀ strict, ∃ t, run strict p = some t ∧ Execution strict t p
def approved (p : Program) := (run false p).isSome && (run true p).isSome

theorem complete {p strict} : (run strict p).isSome = true ↔
    ∃ t, run strict p = some t ∧ Execution strict t p := by
  constructor
  · intro ok
    cases eq : run strict p with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,rfl,executed eq⟩
  · rintro ⟨t,eq,_⟩;rw [eq];rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true]
  exact ⟨fun ⟨f,t⟩ s => by cases s;exact complete.mp f;exact complete.mp t,
    fun ok => ⟨complete.mpr (ok false),complete.mpr (ok true)⟩⟩

end JsProof.Test262.HarnessProxy
