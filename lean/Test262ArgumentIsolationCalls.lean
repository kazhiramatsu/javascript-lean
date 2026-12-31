import Test262ArgumentIsolationBody

/-! An actual list is evaluated separately from the expected expression. A bare upper declaration contributes no value. Every read of upper in the admitted syntax follows an assignment of the current arguments object in that activation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

structure Routine where
  sig : Signature
  action : Action
  deriving Lean.ToExpr

def apply (f : Routine) (inputs : List Atom) : Option (List Text × V × Frame) := do
  let m ← start f.sig f.action.locals baseline (inputs.map Atom.value)
  body f.sig.strict m f.action

structure Applied (f : Routine) (inputs : List Atom) (ss : List Text) (v : V) (t : Frame) : Prop where
  call : ∃ m, Entered f.sig f.action.locals baseline (inputs.map Atom.value) m ∧
    m.id = 2 ∧ m.links = (if f.sig.strict then [] else
      ArgumentScripts.aliases 0 f.sig.formals (inputs.map Atom.value)) ∧
    Returned f.sig.strict m f.action ss v t

theorem applied {f args ss v t} (ok : apply f args = some (ss,v,t)) : Applied f args ss v t := by
  unfold apply at ok
  obtain ⟨m,hit,done⟩ := unpack ok
  have instantiated := entered hit
  exact ⟨m,instantiated,(actual_id instantiated).1,aliases instantiated,returned done⟩

def same (x y : V) := Properties.same x y

def equalsAt (m : Frame) (k : Key) (v : V) : Bool :=
  match element m k with
  | none => false
  | some x => same x v

def ReadEqual (m : Frame) (k : Key) (v : V) :=
  Get FunctionSurface.call (project m) m.id k (.object m.id) 4 (.normal v,project m)

theorem equal_at {m k v} (ok : equalsAt m k v = true) : ReadEqual m k v := by
  unfold equalsAt at ok
  cases h : element m k with
  | none => rw [h] at ok;cases ok
  | some x =>
    rw [h] at ok
    cases (Properties.same_iff x v).mp ok
    exact reads h

end JsProof.Test262.ArgumentIsolation
