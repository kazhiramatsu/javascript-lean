import Test262DynamicClockPoll
import Test262LiveEval

/-!
ECMA-262 §§9.1.1.5, 10.4.6, 14.7.3 and 16.2. Each ordinary iteration
updates the one exported var binding. The last iteration's value is read
via namespace [[Get]], not copied from a source literal or a host result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicClock
open ModuleLive
open Values

/-- Projection for Link and InitializeEnvironment only. The module's first
    assignment and the loop are executed below and are not passive code. -/
def skeleton (owner : String) : UnitSource :=
  ⟨owner,[.declaration "startTime" (.variable none), .declaration "endTime" (.variable none),
    .publish "endTime" "time"]⟩

def db (owner : String) : Modules.Table := database [skeleton owner]

def start (owner : String) : Location := ⟨owner,"startTime"⟩

def elapsed (owner : String) : Location := ⟨owner,"endTime"⟩

def stamp (n : Nat) : V := .scalar (.number (Number.ofNat n))

def store (s : Env) (loc : Location) (v : V) := put s loc (.direct true (some v))

def Entered (c : Clock) (owner : String) (s : Env) : Prop :=
  slot (start owner) s = some (.direct true (some (stamp (c 1)))) ∧
  ∃ old, slot (elapsed owner) s = some (.direct true (some old))

structure Initial (owner : String) (s : Env) : Prop where
  link : Modules.Links (db owner) owner .ready
  initialized : instantiate (db owner) [skeleton owner] = some s
  origin : slot (start owner) s = some (.direct true (some undef))
  duration : slot (elapsed owner) s = some (.direct true (some undef))
  live : ModuleLive.lookup (db owner) owner "time" = some (.found (elapsed owner))
  noThen : ModuleLive.lookup (db owner) owner "then" = some .absent

variable {s t u : Env} {owner : String} {i last : Nat} {c : Clock} {loc : Location} {v w : V}

theorem distinct (owner : String) : start owner ≠ elapsed owner := by
  intro same
  have bad : "startTime" = "endTime" := congrArg Modules.Binding.localName same
  contradiction

theorem assign (cell : slot loc s = some (.direct true (some v))) (w : V) :
    setValue s loc w = some (.value w, store s loc w) := by
  unfold setValue
  rw [cell]
  rfl

theorem localValue (cell : slot loc s = some (.direct true (some v))) :
    localRead s loc = some (.value v) := by
  unfold localRead
  rw [cell]
  rfl

theorem Initial.beginLoop (h : Initial owner s) (c : Clock) :
    ∃ t, setValue s (start owner) (stamp (c 1)) = some (.value (stamp (c 1)),t) ∧
      Entered c owner t := by
  refine ⟨_, assign h.origin _, here .., undef, ?_⟩
  unfold store
  rw [elsewhere _ (Ne.symm (distinct owner))]
  exact h.duration

/-- A step evaluates the subtraction with the module's local start time,
    writes the duration, then reads the new value for the break condition. -/
structure Tick (clock : Clock) (name : String) (k : Nat) (before after : Env) : Prop where
  readStart : localRead before (start name) = some (.value (stamp (clock 1)))
  write : setValue before (elapsed name) (stamp (inner clock k)) =
    some (.value (stamp (inner clock k)),after)
  readEnd : localRead after (elapsed name) = some (.value (stamp (inner clock k)))

theorem tick (live : Entered c owner s) (i : Nat) :
    ∃ t, Tick c owner i s t ∧ Entered c owner t := by
  obtain ⟨a,old,b⟩ := live
  refine ⟨_, ⟨localValue a, assign b _, localValue (here ..)⟩, ?_, _, here ..⟩
  unfold store
  rw [elsewhere _ (distinct owner)]
  exact a

theorem Tick.writes (step : Tick c owner i s t) :
    t = store s (elapsed owner) (stamp (inner c i)) := by
  have h := step.write
  unfold setValue at h
  cases cell : slot (elapsed owner) s with
  | none => rw [cell] at h; cases h
  | some x =>
    rw [cell] at h
    cases x with
    | indirect => cases h
    | direct b value =>
      cases value <;> cases b <;> cases h
      rfl

inductive Executes (clock : Clock) (name : String) : Nat → Env → Nat → Env → Prop where
  | stop {k : Nat} {before after : Env} : Tick clock name k before after →
    threshold (inner clock k) = true → Executes clock name k before k after
  | more {k final : Nat} {before mid after : Env} : Tick clock name k before mid →
    threshold (inner clock k) = false → Executes clock name (k+1) mid final after →
    Executes clock name k before final after

theorem Executes.poll (steps : Executes c owner i s last t) : Poll c i last := by
  induction steps with
  | stop _ h => exact .stop h
  | more _ h _ ih => exact .next h ih

theorem Poll.execute (p : Poll c i last) (live : Entered c owner s) :
    ∃ t, Executes c owner i s last t := by
  induction p generalizing s with
  | stop h =>
    obtain ⟨t, step, _⟩ := tick live _
    exact ⟨t, .stop step h⟩
  | @next k final h _ ih =>
    obtain ⟨mid, step, next⟩ := tick live k
    obtain ⟨after, later⟩ := ih next
    exact ⟨after, .more step h later⟩

theorem Executes.result (steps : Executes c owner i s last t) :
    slot (elapsed owner) t = some (.direct true (some (stamp (inner c last)))) ∧
      ∀ other, other ≠ elapsed owner → slot other t = slot other s := by
  induction steps with
  | stop step _ =>
    rw [step.writes]
    exact ⟨here .., fun _ ne => elsewhere _ ne _⟩
  | more step _ _ ih =>
    refine ⟨ih.1, ?_⟩
    intro other ne
    rw [ih.2 _ ne, step.writes]
    exact elsewhere _ ne _

theorem Executes.unique (a : Executes c owner i s last t) {j : Nat}
    (b : Executes c owner i s j u) : last = j ∧ t = u := by
  induction a generalizing j u with
  | stop x yes =>
    cases b with
    | stop y _ => exact ⟨rfl,x.writes.trans y.writes.symm⟩
    | more _ no _ => rw [yes] at no; contradiction
  | more x no _ ih =>
    cases b with
    | stop _ yes => rw [yes] at no; contradiction
    | more y _ tail =>
      rw [y.writes, ← x.writes] at tail
      exact ih tail

theorem Initial.observed (h : Initial owner s) (steps : Executes c owner i t last u) :
    member (db owner) u "time" (.space owner) = some (.value (stamp (inner c last))) ∧
    member (db owner) u "then" (.space owner) = some (.value undef) := by
  constructor
  · rw [member, readExport, h.live]
    exact localValue steps.result.1
  · rw [member, readExport, h.noThen]
    rfl

end JsProof.Test262.DynamicClock
