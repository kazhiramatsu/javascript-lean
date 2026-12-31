import Test262ArgumentOwnAttributesCapture
import Test262PropertyHelper

/-! The strict accessor must be callable. Equality of the two fields compares the stored identities. A direct comparison to the declaration is admitted only in the sloppy data-property case. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open ArgumentScripts (Frame)

inductive Query where
  | missing
  | literal (left : Field) (value : V)
  | callable (field : Field)
  | equal (left right : Field)
  deriving Lean.ToExpr

def hasCall (m : Frame) : V → Bool
  | .object i => (DescriptorScripts.functionAt m.heap i).isSome
  | _ => false

def query (m : Frame) (shot : Snapshot) : Query → Option Bool
  | .missing => some (match shot with | .absent => true | _ => false)
  | .literal k v => do return Properties.same (← readField shot k) v
  | .callable k => do return hasCall m (← readField shot k)
  | .equal a b => do return Properties.same (← readField shot a) (← readField shot b)

inductive Passed (m : Frame) (shot : Snapshot) : Query → Prop
  | missing : shot = .absent → Passed m shot .missing
  | literal {k v} : Fetched shot k v → Passed m shot (.literal k v)
  | callable {k i body} : Fetched shot k (.object i) →
      DescriptorScripts.functionAt m.heap i = some body → Passed m shot (.callable k)
  | equal {a b v} : Fetched shot a v → Fetched shot b v → Passed m shot (.equal a b)

theorem passed {m shot q} (ok : query m shot q = some true) : Passed m shot q := by
  cases q with
  | missing =>
    cases shot with
    | absent => exact .missing rfl
    | record => cases ok
  | literal k v =>
    obtain ⟨x,a,r⟩ := Assign.bind_some_iff.mp ok
    have eq := (Properties.same_iff x v).mp (Option.some.inj r)
    cases eq
    exact .literal (fetched a)
  | callable k =>
    obtain ⟨x,a,r⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | primitive | symbol => cases r
    | object i =>
      change some (DescriptorScripts.functionAt m.heap i).isSome = some true at r
      cases h : DescriptorScripts.functionAt m.heap i with
      | none => rw [h] at r; cases r
      | some b => exact .callable (fetched a) h
  | equal a b =>
    obtain ⟨x,hx,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨y,hy,r⟩ := Assign.bind_some_iff.mp r
    have eq := (Properties.same_iff x y).mp (Option.some.inj r)
    cases eq
    exact .equal (fetched hx) (fetched hy)

end JsProof.Test262.ArgumentOwnAttributes
