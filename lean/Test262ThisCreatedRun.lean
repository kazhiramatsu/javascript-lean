import Test262ThisCreatedConstructor

/-!
The second test observes either an independently constructed receiver or the value stored by the initializer. A failed notSameValue and a true disjunct both prevent the next construction. The exact result determines which syntactic form retained receiver identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisCreated
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)
open Values (Text)
open ThisNest (Form Closure)

def same (guarded : Bool) (a b : V) :=
  if guarded then GeneratorMeta.strict a b else Properties.same a b

def reread (mode hold : Bool) (x : V) (t : Store) :=
  if hold then some (Objects.Completion.normal x,t) else create mode t

def finish (mode hold guarded : Bool) (x : V) (t : Store) : Option Trial := do
  if same guarded x root then none
  else
    let (.normal y,u) ← reread mode hold x t | none
    if same guarded (str (typeofValue u y)) (str "undefined") then none
    else pure ⟨x,y,u⟩

def build (mode hold guarded : Bool) : Option Trial := do
  let (.normal x,t) ← create mode installed | none
  finish mode hold guarded x t

theorem short_circuit (mode hold guarded) :
    finish mode hold guarded root (next installed) = none := by cases guarded <;> rfl

def produced (hold : Bool) : Trial :=
  if hold then ⟨.object 23,.object 23,next installed⟩
  else ⟨.object 23,.object 24,next (next installed)⟩

theorem build_exact (mode hold guarded : Bool) :
    build mode hold guarded = some (produced hold) := by
  rw [build,(two_fresh mode).1]
  change finish mode hold guarded (.object 23) (next installed) = _
  rw [finish,reread,(two_fresh mode).2.1]
  cases hold <;> cases guarded <;> rfl

theorem identity (ok : build mode hold guarded = some out) :
    out.first ≠ root ∧ typeofValue out.heap out.last = "object" ∧
    (out.first = out.last ↔ hold = true) := by
  rw [build_exact] at ok
  cases ok
  cases hold
  · exact ⟨(by intro eq;cases eq),rfl,⟨(by intro eq;cases eq),(by intro eq;cases eq)⟩⟩
  · exact ⟨(by intro eq;cases eq),rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩

inductive Program where
  | typed (hasFn : Bool) (a b : Check)
  | made (target : Closure) (guarded : Bool)
  deriving Lean.ToExpr

def held : Form → Bool
  | .immediate => true
  | .declaration | .assigned => false

def Program.count : Program → Nat
  | .typed .. => 2
  | .made _ guarded => if guarded then 0 else 2

def run (strict : Bool) : Program → Option Trial
  | .typed hasFn a b => pair strict hasFn a b
  | .made f guarded => build (f.mode strict) (held f.form) guarded

def Runs (strict : Bool) : Program → Trial → Prop
  | .typed hasFn a b,out => Paired strict hasFn a b out
  | .made f _,out => produced (held f.form) = out

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  cases p with
  | typed => exact pair_iff
  | made =>
    rw [run,build_exact,Runs]
    exact ⟨Option.some.inj,fun eq => congrArg some eq⟩

theorem Runs.unique (x : Runs strict p out) (y : Runs strict p other) : out = other :=
  Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

theorem Runs.created (ok : Runs strict (.made f guarded) out) :
    out.first ≠ root ∧ typeofValue out.heap out.last = "object" ∧
    (out.first = out.last ↔ f.form = .immediate) := by
  obtain ⟨fresh,kind,ident⟩ := identity (mode := f.mode strict)
    (hold := held f.form) (guarded := guarded) (run_iff.mpr ok)
  refine ⟨fresh,kind,ident.trans ?_⟩
  cases f.form <;> decide

end JsProof.Test262.ThisCreated
