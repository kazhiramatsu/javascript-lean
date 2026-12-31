import Test262TemporalMonthLoopRun

/-!
A new lexical date binding is uninitialized while the year and month properties are read. Each month must construct a live receiver and complete the suffix test before the next month begins.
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
variable {s u : Frame S} {k : Key} {body : Action S} {keep : Frame S → Prop}
  {test : Nat → Bool} {stop count : Nat}

def waiting (e : Env) := e.push date ⟨none,false⟩
def bound (e : Env) (i : ObjectId) := (waiting e).push date ⟨some (.object i),false⟩

structure Body (strict : Bool) (e : Env) (y m : Nat) (i : ObjectId) : Prop where
  scope : e.declare (.script strict) date .constant = some (waiting e)
  pending : (waiting e).read (.script strict) date = none
  first : (waiting e).read (.script strict) year = some (value y)
  second : (waiting e).read (.script strict) month = some (value m)
  init : (waiting e).initialize date (.object i) = some (bound e i)
  use : (bound e i).read (.script strict) date = some (.object i)

theorem bindings (i : ObjectId) (empty : s.env.locals = [])
    (yr : Counter strict s year y) (mo : Counter strict s month m) :
    Body strict s.env y m i := by
  obtain ⟨⟨target,locals⟩,w,a⟩ := s
  change locals = [] at empty
  subst locals
  exact ⟨rfl,rfl,yr,mo,rfl,rfl⟩

def Visit (strict : Bool) (r : Host) (fn : ObjectId) (p : Program) (y : Nat) : Action S :=
  fun m s t => t.env = s.env ∧ ∃ i v,
    Body strict s.env y m i ∧
    TemporalMove.Made strict r p.context (waiting s.env) (input p y m)
      s.world s.calendar i v t.world t.calendar ∧
    Observed r fn p t.world t.calendar i v

theorem visit (strict : Bool) (r : Host) (fn : ObjectId) (p : Program) (y : Nat) :
    Closed (S := S) strict r fn p month (one p y) (fun s => Counter strict s year y)
      (Visit strict r fn p y) := by
  intro m s _ ok ready old current
  have state : State r p.context {} (waiting s.env) s.world s.calendar :=
    ⟨ready.live.ready,by intro q x h; cases h⟩
  cases result : make p.context {} (input p y m) with
  | none => rw [one,result] at ok; cases ok
  | some v =>
    obtain ⟨i,t,b,made,good,slot,ex⟩ := TemporalMove.made strict state result
    have live := ready.live.keep ex.kept
    exact ⟨⟨s.env,t,b⟩,⟨rfl,i,v,bindings i ready.localScope old current,
      made,observed live slot good⟩,⟨live,ready.globals,ready.localScope⟩,old,current,ex⟩

def Year (strict : Bool) (r : Host) (fn : ObjectId) (p : Program) : Action S :=
  fun y s z => Loop strict month 1 13 (Visit strict r fn p y) s z ∧ Counter strict z month 13

theorem yearBody (strict : Bool) (r : Host) (fn : ObjectId) (p : Program) :
    Closed (S := S) strict r fn p year (twelve p) (fun _ => True) (Year strict r fn p) := by
  intro y s _ ok ready _ current
  have stable : Stable (S := S) strict month (fun u => Counter strict u year y) :=
    fun h old => h.other (by decide : year ≠ month) old
  obtain ⟨z,run,rz,pin,last,ext⟩ := loop (visit strict r fn p y) (by decide) stable
    (by decide : 1 ≤ 13) (by decide) ok ready current
  exact ⟨z,⟨run,last⟩,rz,trivial,pin,ext⟩

end JsProof.Test262.TemporalMonthLoop
