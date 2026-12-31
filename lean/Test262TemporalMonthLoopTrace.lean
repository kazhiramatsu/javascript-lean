import Test262TemporalMonthLoopAccess

/-!
The inner loop changes a global var. Carry the environment through both loops and require an actual read of the current binding after the body and before its postfix update.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {p : Program} {fn i : ObjectId} {v : DateValue}
  {w t z : World S} {a b d : Calendars} {e f g : Env} {strict : Bool} {y m : Nat}

structure Frame (S : Type) where
  env : Env
  world : World S
  calendar : Calendars

def year := key "year"
def month := key "month"
def date := key "date"
def names := [year,month]

structure Ready (r : Host) (fn : ObjectId) (p : Program) (s : Frame S) : Prop where
  live : Live r fn p s.world
  globals : TemporalChain.Vars names s.env
  localScope : s.env.locals = []

def Counter (strict : Bool) (s : Frame S) (k : Key) (i : Nat) :=
  s.env.read (.script strict) k = some (value i)

structure Assigned (strict : Bool) (s : Frame S) (k : Key) (i : Nat) (t : Frame S) : Prop where
  write : Write strict s.env k (value i) t.env
  heap : t.world = s.world
  calendar : t.calendar = s.calendar

abbrev Action (S : Type) := Nat → Frame S → Frame S → Prop

inductive Trace (strict : Bool) (k : Key) (stop : Nat) (body : Action S) :
    Nat → Frame S → Frame S → Prop where
  | done {s : Frame S} : Counter strict s k stop → CountedLoop.compare stop stop = false →
      Trace strict k stop body stop s s
  | more {s t u z : Frame S} {i : Nat} : Counter strict s k i → CountedLoop.compare i stop = true →
      body i s t → Counter strict t k i → Increment i → Assigned strict t k (i+1) u →
      Trace strict k stop body (i+1) u z → Trace strict k stop body i s z

def Loop (strict : Bool) (k : Key) (start stop : Nat) (body : Action S) (s z : Frame S) :=
  ∃ t, Assigned strict s k start t ∧ Trace strict k stop body start t z

variable {s u : Frame S} {k : Key}

theorem Assigned.other {q : Key} (h : Assigned strict s k i u) (diff : q ≠ k)
    (old : Counter strict s q y) : Counter strict u q y := by
  unfold Counter TopLevel.Env.read at old ⊢
  rw [h.write.locals,h.write.other q diff]
  exact old

theorem assign (strict : Bool) (i : Nat) (ready : Ready r fn p s) (mem : k ∈ names) :
    ∃ t, Assigned strict s k i t ∧ Ready r fn p t ∧ Counter strict t k i := by
  obtain ⟨f,h,vars⟩ := TemporalChain.write strict (value i) ready.globals mem
  exact ⟨⟨f,s.world,s.calendar⟩,⟨h,rfl,rfl⟩,
    ⟨ready.live,vars,h.locals.trans ready.localScope⟩,h.read⟩

def Closed (strict : Bool) (r : Host) (fn : ObjectId) (p : Program)
    (k : Key) (test : Nat → Bool) (keep : Frame S → Prop) (body : Action S) :=
  ∀ i s, i+1 ≤ 2^53 → test i = true → Ready r fn p s → keep s → Counter strict s k i →
    ∃ t, body i s t ∧ Ready r fn p t ∧ keep t ∧ Counter strict t k i ∧
      Extension s.world s.calendar t.world t.calendar

def Stable (strict : Bool) (k : Key) (keep : Frame S → Prop) :=
  ∀ {s t i}, Assigned strict s k i t → keep s → keep t

end JsProof.Test262.TemporalMonthLoop
