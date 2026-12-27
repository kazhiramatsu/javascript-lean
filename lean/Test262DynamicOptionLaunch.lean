import Test262DynamicOptionInterrupt
import Test262DynamicOptionErrors
import Test262AsyncGeneratorBrandTask

/-!
Turn each checked rejection into a native promise allocation, rejection and immediate then. Each fresh TypeError has the input index as its object identity. Captured errors reuse their original Test262Error identity. The Promise.all layout and generic resolve-element operations are shared with AsyncGeneratorBrand. No generator receiver validation or instanceof test occurs here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault
open AsyncGeneratorBrand (Site Ops Job request child group passed terminal array)
open Objects.Assign (bind_some_iff)

inductive Probe where
  | identity | constructor
  deriving Repr, DecidableEq

inductive Program where
  | single (c : Call)
  | batch (first : Call) (rest : List Call)
  deriving Repr

def Program.probe : Program → Probe
  | .single _ => .identity
  | .batch .. => .constructor

def Program.calls : Program → List Call
  | .single c => [c]
  | .batch c cs => c :: cs

def rejection (index : Nat) : Reason → Async.Outcome
  | .original => .rejected (.testError 0)
  | _ => .rejected (.object index)

def Probe.expected (index : Nat) : Probe → Async.Outcome
  | .identity => .rejected (.testError 0)
  | .constructor => .rejected (.object index)

def probe (mode : Probe) (i : Nat) : Async.Outcome → Bool
  | .rejected (.testError 0) => mode == .identity
  | .rejected (.object id) => mode == .constructor && id == i && sameCtor .type .type
  | _ => false

theorem probe_correct (mode : Probe) (i : Nat) (reason : Reason) :
    probe mode i (rejection i reason) = true ↔ rejection i reason = mode.expected i := by
  have self : (i == i) = true := Nat.beq_refl i
  cases mode <;> cases reason <;> simp only [rejection,probe,Probe.expected,self]
  all_goals first
    | exact ⟨fun _ => True.intro,fun _ => rfl⟩
    | exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

structure Failure where
  reason : Reason
  effects : Log
  deriving Repr

def rejectedCall (c : Call) : Option Failure := do
  let (.reject reason,log) ← c.evaluate | none
  return ⟨reason,log⟩

def collectFailures : List Call → Option (List Failure)
  | [] => some []
  | c :: cs => do
    let first ← rejectedCall c
    return first :: (← collectFailures cs)

def Issues (c : Call) (fault : Failure) : Prop :=
  Applied c (.reject fault.reason,fault.effects) ∧
  ∀ s : Interrupt.Store, Interrupt.continueWith s c.specifier (.ok c.options) =
    some (.normal (.reject fault.reason),{s with fresh := s.fresh + 1})

theorem issued {c fault} (ok : rejectedCall c = some fault) : Issues c fault := by
  obtain ⟨⟨a,log⟩,step,ok⟩ := bind_some_iff.mp ok
  cases a with
  | request => cases ok
  | reject r =>
    cases ok
    exact ⟨evaluated.mp step,fun _ => Interrupt.rejected step⟩

inductive Issued : List Call → List Failure → Prop where
  | stop : Issued [] []
  | step : Issues c fault → Issued cs more → Issued (c :: cs) (fault :: more)

theorem all_issued {cs errors} (ok : collectFailures cs = some errors) : Issued cs errors := by
  induction cs generalizing errors with
  | nil => cases ok; exact .stop
  | cons c cs ih =>
    rw [collectFailures] at ok
    obtain ⟨_,one,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,others,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .step (issued one) (ih others)

def launch : Nat → List Failure → Ops
  | _,[] => []
  | i,f :: fs =>
    .alloc :: .settle (request i) (rejection i f.reason) :: .alloc ::
    .on (request i) (.inspect i .type) :: launch (i+1) fs

def collect : Nat → List Call → Ops
  | _,[] => []
  | i,_ :: cs => .alloc :: .on (child i) (.collect i) :: collect (i+1) cs

def Program.suffix (p : Program) : Ops :=
  let n := p.calls.length
  match p.probe with
  | .identity => [.alloc,.on (child 0) .done]
  | .constructor =>
    .alloc :: (collect 0 p.calls ++
      [.alloc,.on (group n) .pass,.alloc,.on (passed n) .done])

def Program.commands (p : Program) : Option Ops := do
  let failures ← collectFailures p.calls
  return launch 0 failures ++ p.suffix

theorem Program.dispatched {p : Program} {ops} (h : p.commands = some ops) :
    ∃ failures, Issued p.calls failures ∧ ops = launch 0 failures ++ p.suffix := by
  obtain ⟨failures,all,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨_,all_issued all,rfl⟩

end JsProof.Test262.DynamicOption.Fault
