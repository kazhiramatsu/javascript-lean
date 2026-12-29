import Test262AtomicWaitGate

/-!
ECMA-262 edition 16, AgentCanSuspend and DoWait step 10. Extend the existing argument and validation semantics at its continuation boundary. A denial cannot override an earlier abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicPermit
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (unpack repack)
open Values (Text)
open AtomicAccess (Fault Request Read Location)
open AtomicWaitGate (Pending Record Resume Event Route Next Answer Layout Context Arg Call
  Probe Slot Declarations remember remembered)

/-- The host capability belongs to the active agent. The continuation
    can create a waiter list, read data, or run a suspension protocol.
    None of these can run on the false branch of DoWait step 10. -/
def permit (canBlock : Bool) (later : Resume S) : Resume S
  | .wait loc false x ms,s =>
      if canBlock then later (.wait loc false x ms) s else (.error .typeError,s)
  | pending,s => later pending s

def restrict (canBlock : Bool) (r : Route) : Route :=
  match r.next with
  | .pending (.wait _ false _ _) =>
    if canBlock then r else ⟨.done (.raised .typeError),r.log⟩
  | _ => r

theorem replayed (r : Route) (flag : Bool) (mark : Record S) (later : Resume S) (s : S) :
    (restrict flag r).replay mark later s = r.replay mark (permit flag later) s := by
  cases r with
  | mk next log =>
    cases next with
    | done => rfl
    | pending p =>
      cases p with
      | notify => rfl
      | wait loc mode x ms => cases mode <;> cases flag <;> rfl

def execute (flag : Bool) (l : Layout) (defs : Declarations) (c : Call)
    (mark : Record S) (later : Resume S) : Request S :=
  c.eval l defs mark (permit flag later)

theorem sound (flag : Bool) (l : Layout) (defs : Declarations) (c : Call)
    (mark : Record S) (later : Resume S) (s : S) :
    (restrict flag (c.route l defs)).replay mark later s =
      execute flag l defs c mark later s := by
  rw [replayed,execute,Call.sound]

def Stops (flag : Bool) (l : Layout) (defs : Declarations) (c : Call) (a : Answer)
    (effects : List Event) :=
  ∀ (S : Type) (mark : Record S) (later : Resume S) s,
    execute flag l defs c mark later s = (a.value,effects.foldl mark s)

theorem stopped_iff {c : Call} :
    restrict flag (c.route l defs) = ⟨.done a,log⟩ ↔ Stops flag l defs c a log := by
  constructor
  · intro ok S mark later s
    rw [← sound,ok]
    rfl
  · intro all
    have seen := all _ remember (fun _ s => (.ok 1,s)) []
    rw [← sound] at seen
    cases branch : restrict flag (c.route l defs) with
    | mk next effects =>
      rw [branch,Route.replay,remembered,remembered,List.nil_append,List.nil_append] at seen
      cases next with
      | pending _ => cases a <;> cases seen
      | done b =>
        obtain ⟨same,kept⟩ := Prod.mk.inj seen
        cases Answer.injective same
        cases kept
        rfl

theorem Stops.unique (a : Stops flag l defs c outcome log)
    (b : Stops flag l defs c other effects) : outcome = other ∧ log = effects := by
  have eq := (stopped_iff.mpr a).symm.trans (stopped_iff.mpr b)
  cases eq
  exact ⟨rfl,rfl⟩

theorem earlier (stopped : AtomicWaitGate.Stops l defs c a log) (flag : Bool) :
    Stops flag l defs c a log :=
  fun _ mark later => stopped _ mark (permit flag later)

theorem denied {c : Call} (pending : c.route l defs = ⟨.pending (.wait loc false x ms),log⟩) :
    Stops false l defs c (.raised .typeError) log := by
  apply stopped_iff.mp
  rw [pending]
  rfl

theorem allowed (l : Layout) (defs : Declarations) (c : Call)
    (mark : Record S) (later : Resume S) (s : S) :
    execute true l defs c mark later s = c.eval l defs mark later s := by
  rw [← sound,← Call.sound]
  cases c.route l defs with
  | mk next log =>
    cases next with
    | done => rfl
    | pending p =>
      cases p with
      | notify => rfl
      | wait loc mode x ms => cases mode <;> rfl

theorem forwarded {c : Call} {s : S} {later : Resume S} (pending : c.route l defs = ⟨.pending p,log⟩)
    (forward : permit flag later p s = later p s)
    (mark : Record S) (base : S) (atGate : log.foldl mark base = s) :
    execute flag l defs c mark later base = later p s := by
  rw [← sound,replayed,pending,Route.replay,atGate]
  exact forward

theorem async (flag : Bool) (later : Resume S) (loc : Location) (x ms : Nat) (s : S) :
    permit flag later (.wait loc true x ms) s = later (.wait loc true x ms) s := rfl

theorem notify (flag : Bool) (later : Resume S) (loc : Location) (count : Nat) (s : S) :
    permit flag later (.notify loc count) s = later (.notify loc count) s := rfl

end JsProof.Test262.AtomicPermit
