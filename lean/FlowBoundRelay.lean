import FlowBoundMethods
import FlowBoundCommands
import Test262BoundDispatch

/-! A target's writable apply property can change without redirecting
a bound call. Read the stored binding at dispatch, after the write. A
restricted access inside the target forwards the exact error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundRelay
open BoundDispatch
open BoundSurface (Store V Extra Declaration)
open Objects.BoundProperties (Restricted)
open Flow.BoundMethods (dispatch)
open Flow.VM (Trace)
open Flow.ObjectEffect (inspect inspect_iff)

abbrev Input := BoundDispatch.Program

def install (d : Declaration) (self : V) : BoundCommands.Code Unit :=
  .write (create d self) (inspect fun h => BoundSurface.callable h BoundSurface.wrapper)

def Created (d : Declaration) (self : V) : Prop :=
  Trace BoundCommands.expand (Flow.VM.start (install d self) BoundSurface.start)
    (Flow.VM.start (.done ()) (create d self))

def replace (d : Declaration) (self : V) : Prop :=
  Trace BoundCommands.expand
    (Flow.VM.start (BoundCommands.put BoundSurface.target applyKey (.object replacement)
      (.normal true)) (ready d self)) (Flow.VM.start (.done ()) (after d self))

def invoke (xs : List Values.Datum) :
    Flow.ObjectEffect.Code Extra Flow.BoundMethods.Apply (Objects.Completion V) V :=
  .read fun h =>
    match h.extra.captured with
    | none => .blocked "unregistered bound function"
    | some b => Flow.BoundMethods.invoke b .undef (xs.map BoundInvocation.bindingValue)

def Executes (h : Store) (key : Option Restricted) (args : List Values.Datum)
    (out : Objects.Completion V) (t : Store) : Prop :=
  Trace (dispatch (targetCall key)) (Flow.VM.start (invoke args) h)
    (Flow.VM.start (.done out) t)

theorem created_iff {d : Declaration} {self : V} :
    Created d self ↔ BoundDispatch.Created d self (create d self) := by
  rw [Created,Flow.VM.execution_iff,install,Flow.Runs.write_iff,inspect_iff]
  obtain ⟨node,slots,_,fresh⟩ := created d self
  exact ⟨fun hit => ⟨node,slots,hit.1,fresh⟩,fun ok => ⟨ok.2.2.1,rfl⟩⟩

theorem replace_iff {d : Declaration} {self : V} :
    replace d self ↔ Replaced d self := by
  rw [replace,Flow.VM.execution_iff]
  obtain ⟨read,_,last⟩ := replaced d self
  exact ⟨fun ran => ⟨read,BoundCommands.put_iff.mp ran,last⟩,
    fun ok => BoundCommands.put_iff.mpr ok.2.1⟩

theorem execution_iff {h t : Store} {k : Option Restricted} {args : List Values.Datum}
    {out : Objects.Completion V} :
    Executes h k args out t ↔ BoundDispatch.invoke h k args = some (out,t) := by
  rw [Executes,Flow.VM.execution_iff,invoke,Flow.Runs.read_iff,BoundDispatch.invoke]
  cases h.extra.captured with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some b => exact Flow.BoundMethods.call_iff

def Accepted : Input → Prop
  | .discard name xs => Created (descriptor name "" xs) (receiver xs)
  | .relay target name k xs want =>
    let d := anonymous target name
    let h := create d here
    Created d here ∧
    Objects.Get BoundSurface.invoke h BoundSurface.wrapper k.key (.object BoundSurface.wrapper)
      6 (.typeError,h) ∧ Executes h (some k) xs .typeError h ∧ want = .typeError
  | .shadow target name xs ys want =>
    let d := descriptor target name xs
    let self := receiver xs
    let t := after d self
    Created d self ∧ replace d self ∧ Executes t none ys (.normal .undef) t ∧ want = .normal

theorem accepted_iff {p : Input} : Accepted p ↔ BoundDispatch.Verified p := by
  cases p with
  | discard => exact created_iff
  | relay => exact and_congr created_iff (and_congr Iff.rfl (and_congr execution_iff Iff.rfl))
  | shadow => exact and_congr created_iff (and_congr replace_iff (and_congr execution_iff Iff.rfl))

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Accepted p

theorem pass_iff {strict src} : Pass strict src ↔ BoundDispatch.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundRelay
