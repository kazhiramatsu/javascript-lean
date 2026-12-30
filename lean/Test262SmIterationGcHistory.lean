import Test262SmIterationGcBridge

/-!
Each assertion replays one exact request on a suspended state and two SameValue checks or a constructor-sensitive catch. The same trace result is necessary and sufficient through the direct and delegate forms, for arbitrary histories. A partial history is never counted as completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

-- Scope fresh for each test. The error passed via 'exn' is distinct from
-- a second freshly constructed Sentinel with the same constructor.
def sentinel (ctor : Nat) : Object :=
  {prototype := some 0,properties := [(key "constructor",.data (.object ctor) true false true)]}

def heap : Store := ⟨[{}, {}, sentinel 1, {}, sentinel 3,
  {prototype := some 2},{prototype := some 2},{prototype := some 4}],()⟩

def ctor : V → Option Nat
  | .object 5 | .object 6 => some 1
  | .object 7 => some 3
  | _ => none

theorem actual_ctor (ok : ctor v = some c) (call : Calls Unit) :
    ∃ i, v = .object i ∧ Get call heap i (key "constructor") v 2 (.normal (.object c),heap) := by
  unfold ctor at ok
  split at ok <;> cases ok <;> exact ⟨_,rfl,get_iff.mpr rfl⟩

inductive Expect where
  | result (v : V) (done : Bool)
  | throws (ctor : Nat)
  deriving Repr, Lean.ToExpr

def matchesOutput : Expect → Output → Bool
  | .result a b,.result x d => Properties.same a x && decide (b = d)
  | .throws c,.thrown x => decide (ctor x = some c)
  | _,_ => false

inductive Matches : Expect → Output → Prop where
  | result : Matches (.result v d) (.result v d)
  | throws : ctor v = some c → Matches (.throws c) (.thrown v)

theorem matching : matchesOutput exp out = true ↔ Matches exp out := by
  constructor
  · intro ok
    cases exp <;> cases out <;> first
      | cases ok
      | rw [matchesOutput,Bool.and_eq_true,Properties.same_iff,decide_eq_true_eq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .result
      | exact .throws (of_decide_eq_true ok)
  · intro ok
    cases ok with
    | result => simp only [matchesOutput,Bool.and_eq_true,Properties.same_iff,decide_eq_true_eq,
        true_and]
    | throws hit => exact decide_eq_true hit

structure Check where
  request : Query
  expect : Expect
  deriving Repr, Lean.ToExpr

abbrev History := List Check

def replay : History → State → Option State
  | [],s => some s
  | c::cs,s => do
    let (a,t) ← call s c.request
    guard (matchesOutput c.expect a)
    replay cs t

def Transfer (delegate : Bool) := if delegate then Bridge else Step

inductive Played (delegate : Bool) : State → History → State → Prop where
  | nil : Played delegate s [] s
  | cons : Transfer delegate s c.request a m → Matches c.expect a →
      Played delegate m cs t → Played delegate s (c::cs) t

theorem transfer_iff : call s q = some (a,t) ↔ Transfer delegate s q a t := by
  cases delegate
  · exact step_iff
  · exact step_iff.trans bridge_iff

theorem replay_iff (delegate : Bool) : replay cs s = some t ↔ Played delegate s cs t := by
  induction cs generalizing s with
  | nil =>
    exact ⟨fun h => by cases h;exact .nil,fun h => by cases h;rfl⟩
  | cons c cs ih =>
    rw [replay]
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,rest⟩ := unpack ok
      obtain ⟨_,agrees,rest⟩ := unpack rest
      exact .cons (transfer_iff.mp ran) (matching.mp (GeneratorMeta.guarded agrees)) (ih.mp rest)
    · intro seen
      cases seen with
      | cons ran agrees rest =>
        have same := matching.mpr agrees
        exact repack (transfer_iff.mpr ran)
          (repack (show guard _ = some () from by rw [guard,ite_eq_left same];rfl) (ih.mpr rest))

theorem Played.both (a : Played b s cs t) (other : Bool) : Played other s cs t :=
  (replay_iff other).mp ((replay_iff b).mpr a)

theorem Played.unique (a : Played b s cs t) (z : Played d s cs u) : t = u :=
  Option.some.inj (((replay_iff b).mpr a).symm.trans ((replay_iff d).mpr z))

def initial (b : Body) : State := ⟨.start b,0⟩
def complete (n : Nat) : State := ⟨.closed,n⟩

def run (b : Body) (cs : History) : Option Nat :=
  match replay cs (initial b) with
  | some ⟨.closed,n⟩ => some n
  | _ => none

def Both (b : Body) (cs : History) (n : Nat) :=
  ∀ delegate, Played delegate (initial b) cs (complete n)

theorem run_iff : run b cs = some n ↔ Both b cs n := by
  constructor
  · intro hit delegate
    unfold run at hit
    cases ran : replay cs (initial b) with
    | none => rw [ran] at hit;cases hit
    | some t =>
      obtain ⟨phase,k⟩ := t
      rw [ran] at hit
      cases phase <;> cases hit
      exact (replay_iff delegate).mp ran
  · intro all
    unfold run
    rw [(replay_iff false).mpr (all false)]
    rfl

end JsProof.Test262.SmIterationGc
