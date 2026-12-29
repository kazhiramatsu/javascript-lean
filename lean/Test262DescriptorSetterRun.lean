import Test262DescriptorDiagnostic
import Test262DescriptorCallbacks

/-! Mix ordinary descriptor operations with named callback bodies.
Explicit assignments use the stored methods, while integrity operations
and the helper checks keep their established descriptor semantics. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSetter
open Objects
open DescriptorScripts (Store)
open DescriptorCallbacks (World Method)
open Objects.Assign (bind_some_iff)

inductive Command where
  | base (block : DescriptorFlow.Block)
  | callback (stmt : DescriptorCallbacks.Statement)
  deriving Repr, Lean.ToExpr

abbrev Program := List Command

def reserve (s : Store) : Command → Store
  | .base b => DescriptorFlow.setup s b
  | .callback a => DescriptorCallbacks.reserve s a

def start (p : Program) : World := ⟨p.foldl reserve DescriptorScripts.fresh,[]⟩

def step (strict : Bool) (w : World) : Command → Option World
  | .base b => do
    let s ← DescriptorFlow.step strict true w.heap b
    return ⟨s,w.methods⟩
  | .callback a => DescriptorCallbacks.step w a

def Step (strict : Bool) (w : World) (a : Command) (u : World) :=
  match a with
  | .base b => ∃ s, DescriptorFlow.Applies strict true w.heap b s ∧ u = World.mk s w.methods
  | .callback a => DescriptorCallbacks.Step w a u

theorem step_iff {strict w a u} : step strict w a = some u ↔ Step strict w a u := by
  cases a with
  | callback => exact DescriptorCallbacks.step_iff
  | base b =>
    rw [step]
    constructor
    · intro ok
      obtain ⟨s,done,last⟩ := bind_some_iff.mp ok
      exact ⟨s,DescriptorFlow.step_iff.mp done,(Option.some.inj last).symm⟩
    · rintro ⟨s,done,rfl⟩
      exact bind_some_iff.mpr ⟨s,DescriptorFlow.step_iff.mpr done,rfl⟩

theorem assigned {strict w x key rhs u} :
    step strict w (.callback (.write x key rhs)) = some u ↔
      DescriptorCallbacks.Assigned w x key rhs u :=
  DescriptorCallbacks.assigned_iff

def flag (x : String) : Method :=
  ⟨[],[(x,.scalar (.constant (.flag true)))],.scalar (.constant .undef)⟩

theorem flag_set {fs : DescriptorCallbacks.Methods} {fn x s}
    (method : fs.lookup fn = some (flag x)) (decl : (DescriptorScripts.lookup s x).isSome = true)
    (recv v : DescriptorScripts.V) :
    DescriptorCallbacks.calls fs fn recv [v] s =
      (.normal .undef,DescriptorScripts.bindName s x (.primitive (.flag true))) := by
  unfold DescriptorCallbacks.calls DescriptorCallbacks.invoke
  rw [method]
  dsimp only [flag,Option.bind_eq_bind,Option.bind]
  rw [DescriptorCallbacks.write,decl]
  rfl

def run (strict : Bool) : World → Program → Option World
  | w,[] => some w
  | w,a::as => do run strict (← step strict w a) as

inductive Executes (strict : Bool) : World → Program → World → Prop where
  | nil : Executes strict w [] w
  | cons : Step strict w a t → Executes strict t as u → Executes strict w (a::as) u

theorem run_iff {strict w p u} :
    run strict w p = some u ↔ Executes strict w p u := by
  induction p generalizing w with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons a as ih =>
    rw [run]
    constructor
    · intro ok
      obtain ⟨t,first,rest⟩ := bind_some_iff.mp ok
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons done more => exact bind_some_iff.mpr ⟨_,step_iff.mpr done,ih.mpr more⟩

def check (p : Program) :=
  (run false (start p) p).isSome && (run true (start p) p).isSome

def Verified (p : Program) := ∀ strict, ∃ t, Executes strict (start p) p t

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  intro strict
  have valid : (run strict (start p) p).isSome = true := by
    cases strict
    · exact a
    · exact b
  cases done : run strict (start p) p with
  | some t => exact ⟨t,run_iff.mp done⟩
  | none => rw [done] at valid;cases valid

end JsProof.Test262.DescriptorSetter
