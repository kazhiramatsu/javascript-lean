import Test262SmCloseDriver

/-!
New generator allocations share counters with earlier trials but have their own suspended state. Each assertion updates its expected counter only after the left operand has been read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open Objects YieldDelegate
open Values (Text)
open GeneratorMeta (flag)

def expected (s : State) (how : Method) (inc : Bool) :=
  if inc then s.expected.bump how else s.expected

def step (s : State) : Command → Option State
  | .create f => some {s with factory := f,status := .start}
  | .equal how inc =>
    let e := expected s how inc
    if s.actual.read how = e.read how then some {s with expected := e} else none
  | .call how arg want => do
    let (out,t) ← invoke s how arg
    if accepted want out then some t else none

inductive Did (s : State) : Command → State → Prop where
  | create : Did s (.create f) {s with factory := f,status := .start}
  | equal (same : s.actual.read how = (expected s how inc).read how) :
      Did s (.equal how inc) {s with expected := expected s how inc}
  | call (ran : Invoked s how arg (answer,t)) (same : accepted want answer = true) :
      Did s (.call how arg want) t

theorem step_iff {s cmd t} : step s cmd = some t ↔ Did s cmd t := by
  constructor
  · intro ok
    cases cmd with
    | create => cases ok;exact .create
    | equal how inc =>
      rw [step] at ok
      dsimp only at ok
      split at ok
      · rename_i same;cases ok;exact .equal same
      · cases ok
    | call how arg want =>
      obtain ⟨⟨got,next⟩,entered,ok⟩ := unpack ok
      dsimp only at ok
      split at ok
      · rename_i same;cases ok;exact .call (invoke_iff.mp entered) same
      · cases ok
  · intro result
    cases result with
    | create => rfl
    | equal same =>
      rw [step]
      dsimp only
      rw [ite_eq_left same]
    | call ran same =>
      rw [step,invoke_iff.mpr ran]
      change (if accepted _ _ then some t else none) = _
      rw [same];rfl

def run : State → Program → Option State
  | s,[] => some s
  | s,item::xs => do run (← step s item) xs

inductive Ran : State → Program → State → Prop where
  | nil : Ran s [] s
  | cons (one : Did s item t) (rest : Ran t xs u) : Ran s (item::xs) u

theorem run_iff {s p t} : run s p = some t ↔ Ran s p t := by
  constructor
  · intro ok
    induction p generalizing s with
    | nil => cases ok;exact .nil
    | cons item p ih =>
      obtain ⟨u,one,tail⟩ := YieldDelegate.unpack ok
      exact .cons (step_iff.mp one) (ih tail)
  · intro proof
    induction proof with
    | nil => rfl
    | cons did _ ih => rw [run,step_iff.mpr did];exact ih

def initial : State := {factory := ⟨false,false,.fields true none⟩}
def Runs (p : Program) := ∃ t, Ran initial p t
def approved (p : Program) := (run initial p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved]
  constructor
  · intro ok
    cases seen : run initial p with
    | none => rw [seen] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp seen⟩
  · rintro ⟨t,seen⟩
    rw [run_iff.mpr seen];rfl

end JsProof.Test262.SmClose
