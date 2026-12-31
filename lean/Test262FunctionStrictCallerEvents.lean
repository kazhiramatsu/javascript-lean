import Test262FunctionStrictCallerAccess

/-! Both layouts throw on every access. The proof keeps the actual getter or setter identity in the log, so it makes no claim that a split engine has the shared intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStrictCaller
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open ThrowType (Accessors Store Invocation invoke pair proto initial functionObject standard splitLayout
  thrower callable addRestricted installed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

structure Probe where
  field : Field
  write : Bool
  typeError : Bool
  deriving Lean.ToExpr

def Probe.selected (q : Probe) (layout : Accessors) :=
  layout q.field (if q.write then .setter else .getter)

def Probe.args (q : Probe) : List V := if q.write then [.undef] else []

def Probe.after (q : Probe) (layout : Accessors) (i : ObjectId) (h : Store) :=
  touched h (q.selected layout) i q.args

def Probe.test (q : Probe) (i : ObjectId) (h : Store) : Option Store := do
  if q.write then
    let (.typeError,t) ← Objects.set invoke h i q.field.key .undef (.object i) 2 | none
    return t
  else
    let (.typeError,t) ← Objects.get invoke h i q.field.key (.object i) 2 | none
    return t

def Active (layout : Accessors) := ∀ k side, callable (layout k side) = true

theorem common : Active (standard thrower) := fun _ _ => rfl

theorem split_active : Active splitLayout := by
  intro k side
  cases k <;> cases side <;> rfl

inductive Restricted (i : ObjectId) (h : Store) (k : Field) : Bool → Store → Prop where
  | get : Get invoke h i k.key (.object i) 2 (.typeError,t) → Restricted i h k false t
  | put : Objects.Set invoke h i k.key .undef (.object i) 2 (.typeError,t) →
      Restricted i h k true t

theorem access {layout i h} (live : Active layout) (q : Probe) (edge : Linked layout h i q.field) :
    Restricted i h q.field q.write (q.after layout i h) := by
  rcases q with ⟨k,w,_⟩
  cases w
  · exact .get (getter edge (live ..) 0)
  · exact .put (setter edge (live ..) 0 .undef)

theorem triggered {i h k w t} (run : Restricted i h k w t) (e : Bool) :
    (Probe.mk k w e).test i h = some t := by
  cases run with
  | get seen =>
    have step := get_iff.mp seen
    simp [Probe.test,step]
  | put seen =>
    have step := set_iff.mp seen
    simp [Probe.test,step]

end JsProof.Test262.FunctionStrictCaller
