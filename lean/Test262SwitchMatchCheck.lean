import Test262SwitchMatchBody

/-!
A fresh result binding is initialized for each call. Ordinary fall-through or an unlabelled break reaches the return reference. The returned integer must match the probe, including after storage in x in the nested test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchMatch
open GeneratorMeta (unpack repack)
open Values (Number)

structure Function where
  init : Nat
  cs : List Clause
  deriving Lean.ToExpr

def Function.start (f : Function) (s : State) :=
  {s with cells := ({} : TryLoop.Store).put .i (.integer f.init)}

def Function.invoke (f : Function) (x : V) (s : State) : Option (Int × State) := do
  guard (decide (f.init ≤ 2^53))
  let (.normal _,t) ← CaseBlock.run .undef (selector x) (body x) f.cs (f.start s) | none
  let value ← t.cells.integer .i
  guard (TryLoop.fits value)
  pure (value,t)

def Called (f : Function) (x : V) (s : State) (v : Int) (t : State) : Prop :=
  f.init ≤ 2^53 ∧ ∃ slot,
    CaseBlock.Execution .undef (selector x) (body x) f.cs (f.start s) (.normal slot,t) ∧
    t.cells.integer .i = some v ∧ TryLoop.fits v = true

theorem invoke_iff {f : Function} {x s v t} : f.invoke x s = some (v,t) ↔ Called f x s v t := by
  constructor
  · intro ok
    obtain ⟨_,fits,ok⟩ := unpack ok
    obtain ⟨⟨r,u⟩,exec,ok⟩ := unpack ok
    cases r with
    | normal slot =>
      obtain ⟨n,value,ok⟩ := unpack ok
      obtain ⟨_,range,last⟩ := unpack ok
      cases last
      exact ⟨of_decide_eq_true (GeneratorMeta.guarded fits),slot,CaseBlock.run_iff.mp exec,
        value,GeneratorMeta.guarded range⟩
    | _ => cases ok
  · rintro ⟨init,slot,exec,value,range⟩
    refine repack (x := ()) ?_ (repack (CaseBlock.run_iff.mpr exec)
      (repack value (repack (x := ()) ?_ rfl)))
    · unfold guard;rw [ite_eq_left (decide_eq_true init)];rfl
    · unfold guard;rw [ite_eq_left range];rfl

theorem Called.exact {f x s v t} (ok : Called f x s v t) :
    Frame s t ∧ TryLoop.Accurate (.ofNat f.init) ∧ TryLoop.Accurate v := by
  obtain ⟨init,_,exec,_,range⟩ := ok
  have next := run_frame (keeps_body x) exec
  exact ⟨⟨next.fresh,next.x,next.n⟩,Number.int_exact init,
    Number.int_exact (of_decide_eq_true range)⟩

structure Probe where
  arg : Term
  expected : Nat
  save : Bool
  deriving Lean.ToExpr

structure Run where
  world : State
  stored : Option Int := none

def Probe.record (p : Probe) (v : Int) (s : State) (old : Option Int) : Run :=
  ⟨s,if p.save then some v else old⟩

def Probe.observed (p : Probe) (u : Run) (v : Int) := if p.save then u.stored else some v

def Probe.step (f : Function) (p : Probe) (s : Run) : Option Run := do
  let x ← p.arg.eval s.world
  let (v,t) ← f.invoke x s.world
  let u := p.record v t s.stored
  let y ← p.observed u v
  guard (decide (y = .ofNat p.expected))
  pure u

theorem operand (p : Probe) (v : Int) (t old) :
    p.observed (p.record v t old) v = some v := by
  unfold Probe.observed Probe.record
  cases p.save <;> rfl

def Verified (f : Function) (p : Probe) (s u : Run) : Prop :=
  ∃ x t, p.arg.eval s.world = some x ∧ Called f x s.world (.ofNat p.expected) t ∧
    u = p.record (.ofNat p.expected) t s.stored

theorem step_iff {f p s u} : Probe.step f p s = some u ↔ Verified f p s u := by
  constructor
  · intro ok
    obtain ⟨x,arg,ok⟩ := unpack ok
    obtain ⟨⟨v,t⟩,call,ok⟩ := unpack ok
    obtain ⟨y,h,ok⟩ := unpack ok
    rw [operand] at h
    cases h
    obtain ⟨_,hitExpected,eq⟩ := unpack ok
    have same : v = .ofNat p.expected := of_decide_eq_true (GeneratorMeta.guarded hitExpected)
    cases same
    cases eq
    exact ⟨x,t,arg,invoke_iff.mp call,rfl⟩
  · rintro ⟨x,t,arg,call,rfl⟩
    refine repack arg (repack (invoke_iff.mpr call)
      (repack (operand p _ t s.stored) (repack (x := ()) ?_ rfl)))
    unfold guard
    rw [ite_eq_left (decide_eq_true rfl)]
    rfl

def run (f : Function) : List Probe → Run → Option Run
  | [],s => some s
  | p::ps,s => do run f ps (← p.step f s)

inductive Trace (f : Function) : List Probe → Run → Run → Prop where
  | done : Trace f [] s s
  | step : Verified f p s t → Trace f ps t u → Trace f (p::ps) s u

theorem run_iff {f ps s u} : run f ps s = some u ↔ Trace f ps s u := by
  constructor
  · induction ps generalizing s with
    | nil => intro ok;cases ok;exact .done
    | cons p ps ih =>
      intro ok
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .step (step_iff.mp hit) (ih rest)
  · intro h
    induction h with
    | done => rfl
    | step hit _ ih => exact repack (step_iff.mpr hit) ih

theorem Trace.frame {f ps s t} (hit : Trace f ps s t) : Frame s.world t.world := by
  induction hit with
  | done => exact .refl _
  | step h _ ih =>
    obtain ⟨x,w,_,call,rfl⟩ := h
    exact Frame.trans call.exact.1 ih

structure Program where
  box : Option Nat
  n : Option Bool
  f : Function
  probes : List Probe
  deriving Lean.ToExpr

def Program.start (p : Program) : Run := ⟨initial p.box p.n,none⟩

def Observed (p : Program) := ∃ u, Trace p.f p.probes p.start u

def check (p : Program) := (run p.f p.probes p.start).isSome

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases h : run p.f p.probes p.start with
    | none => rw [h] at ok;cases ok
    | some u => exact ⟨u,run_iff.mp h⟩
  · rintro ⟨u,hit⟩
    rw [check,run_iff.mpr hit]
    rfl

end JsProof.Test262.SwitchMatch
