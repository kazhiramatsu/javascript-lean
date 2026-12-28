import Test262ScopeEvalInstantiation
import Test262BindingIterator
import Test262BindingLex
import Test262GeneratorMetaRealm

/-!
ECMA-262 10.2.11 steps 20 and 28. A sloppy activation with parameter expressions has a separate parameter environment, with the callee variable environment outside it and the body records inside it. Prove the projection to the shared three-region closure machine before using that machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open Values (Text Datum)
open ParameterScope (Store Frame Cell Closure Capture parameters variables globals Target
  Region Resolves invoked_iff Ticket Dispatch dispatched deliver)
open GeneratorMeta (unpack repack ascii)
open Defaults (lookup)

structure Activation where
  script : Frame := []
  callee : Frame := []
  params : Frame := []
  varEnv : Frame := []
  lexical : Frame := []

/-- Resolve an identifier against the callee frame, followed by the Script.
Only absent bindings permit fallback. A present uninitialized cell blocks it. -/
def seek (x : String) (frame : Frame) (tail : Option (Option Cell)) : Option (Option Cell) :=
  match Defaults.lookup x frame with
  | some v => some v
  | none => tail

def Activation.lookup (s : Activation) (body : Bool) (x : String) : Option (Option Cell) :=
  let next := seek x s.params (seek x s.callee (Defaults.lookup x s.script))
  if body then seek x s.lexical (seek x s.varEnv next) else next

def Activation.project (s : Activation) : Store :=
  ⟨s.script,s.params ++ s.callee,s.lexical ++ s.varEnv⟩

def route (body : Bool) := if body then variables else parameters

theorem combined (x : String) (f g : Frame) :
    Defaults.lookup x (f ++ g) = seek x f (Defaults.lookup x g) := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨k,v⟩ := p
    by_cases same : x = k
    · simp only [List.cons_append,Defaults.lookup,same,ite_true,seek]
    · simp only [List.cons_append,Defaults.lookup,same,ite_false,ih,seek]

def layer (slot : Option (Option Cell)) (tail : Option Cell) :=
  match slot with
  | some v => v
  | none => tail

theorem read_cons (s : Store) (r : ParameterScope.Region) (cs : ParameterScope.Chain)
    (x : String) :
    s.read x (r :: cs) = layer (s.slot r x) (s.read x cs) := by
  have step : s.resolve x (r::cs) =
      if (s.slot r x).isSome then some r else s.resolve x cs := rfl
  rw [Store.read,step]
  cases hit : s.slot r x with
  | none => rfl
  | some v =>
    change (do let hit ← s.slot r x; hit) = v
    rw [hit]
    rfl

theorem read_global (s : Store) (x : String) :
    s.read x globals = (Defaults.lookup x s.global).join := by
  change s.read x (.global::[]) = _
  rw [read_cons]
  simp only [Store.slot,Store.frame]
  cases Defaults.lookup x s.global <;> rfl

theorem preserves (s : Activation) (body : Bool) (x : String) :
    s.project.read x (route body) = (s.lookup body x).join := by
  cases body with
  | false =>
    change s.project.read x (.parameter :: globals) = _
    rw [read_cons,read_global]
    simp only [Activation.project,Store.slot,Store.frame,combined,Activation.lookup,seek]
    cases Defaults.lookup x s.params <;> cases Defaults.lookup x s.callee <;> rfl
  | true =>
    change s.project.read x (.variable :: .parameter :: globals) = _
    rw [read_cons,read_cons,read_global]
    simp only [Activation.project,Store.slot,Store.frame,combined,Activation.lookup,seek]
    cases Defaults.lookup x s.lexical <;> cases Defaults.lookup x s.varEnv <;>
      cases Defaults.lookup x s.params <;> cases Defaults.lookup x s.callee <;> rfl

theorem reads_iff (s : Activation) (body : Bool) (x : String) (v : Datum) :
    (Closure.mk (route body) x).invoke s.project = some v ↔
       s.lookup body x = some (some (.value v)) := by
  unfold Closure.invoke
  rw [preserves]
  cases s.lookup body x with
  | none => constructor <;> intro h <;> cases h
  | some live =>
    cases live with
    | none => constructor <;> intro h <;> cases h
    | some c =>
      cases c with
      | function => constructor <;> intro h <;> cases h
      | value d => constructor <;> intro h <;> cases h <;> rfl

theorem callee_visible (s : Activation) (x : String) (v : Datum)
    (formals : Defaults.lookup x s.params = none)
    (varEnv : Defaults.lookup x s.varEnv = none)
    (lexical : Defaults.lookup x s.lexical = none) (body : Bool) :
    let next := {s with callee := (x,some (.value v))::s.callee}
    (Closure.mk (route body) x).invoke next.project = some v := by
  apply (reads_iff ..).mpr
  simp only [Activation.lookup,seek,Defaults.lookup,formals,varEnv,lexical,ite_true]
  cases body <;> rfl

end JsProof.Test262.CallParameter
