import Test262StackNativeInherit
import Test262StackNativeTable
import Test262StackNativeTarget
import Test262StackAccessObserve

/-!
Each constructor loop runs in sequence. Only the Reflect.construct profile gets a predeclared unrelated function. All six scripts require nativeErrors.js.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

inductive Test where
  | shadow (s own : Text)
  | proto (s : Text)
  | derived (s : Text)
  | other (s : Text)
  deriving Repr, Lean.ToExpr

def Test.Ready (x : Test) (h : Store) : Prop :=
  match x with
  | .other _ => Foreign h
  | _ => Frame h

def Test.initial : Test → Store
  | .other _ => declared
  | _ => start

inductive Step : Test → Store → Family → Store → Prop where
  | shadow : Made h f s i u → Shadow u t i v → Step (.shadow s v) h f t
  | proto : Made h f s i u → Inherited u t i j f → Step (.proto s) h f t
  | subclass : Subclass h t f s → Step (.derived s) h f t
  | redirect : Reflected h t f s → Step (.other s) h f t

inductive Loop (x : Test) : Store → List Family → Store → Prop where
  | done : Loop x h [] h
  | more : Step x h f u → Loop x u fs t → Loop x h (f::fs) t

theorem one (x : Test) (ready : x.Ready h) (f : Family) :
    ∃ t, Step x h f t ∧ x.Ready t := by
  cases x with
  | shadow s v =>
    have made := make ready f s
    have changed := shadows made ready v
    exact ⟨_,.shadow made changed,changed.frame⟩
  | proto s =>
    have made := make ready f s
    have child := inherits made
    exact ⟨_,.proto made child,child.frame⟩
  | derived s =>
    have sub := subclass ready f s
    exact ⟨_,.subclass sub,sub.2.2.2.2.1⟩
  | other s =>
    have alt := reflectChecks ready f s
    exact ⟨_,.redirect alt,alt.2.2.2.2.2⟩

theorem all (x : Test) (ready : x.Ready h) (fs : List Family) :
    ∃ t, Loop x h fs t ∧ x.Ready t := by
  induction fs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons f fs ih =>
    obtain ⟨u,first,after⟩ := one x ready f
    obtain ⟨t,more,ok⟩ := ih after
    exact ⟨_,.more first more,ok⟩

def Executes (x : Test) := ∃ t, Loop x x.initial group t ∧ x.Ready t

theorem runs (x : Test) : Executes x := by
  refine all x ?_ _
  cases x with
  | other => exact declared_ready
  | _ => exact initial

inductive Program where
  | native (x : Test) (tag : Text)
  | shadow (s own expected tag : Text)
  | inherited (s direct lookup : Text)
  | prototypes
  | instances (direct inherited call again : Text)
  deriving Repr, Lean.ToExpr

def check : Program → Prop
  | .native _ tag => tag = ascii "string"
  | .shadow _ v exp tag => v = exp ∧ tag = ascii "string"
  | .inherited _ a b => a = ascii "string" ∧ b = ascii "string"
  | .prototypes => True
  | .instances a b c d => a = ascii "string" ∧ b = ascii "string" ∧
      c = ascii "string" ∧ d = ascii "string"

def accepted : Program → Bool
  | .native _ tag => decide (tag = ascii "string")
  | .shadow _ v exp tag => decide (v = exp ∧ tag = ascii "string")
  | .inherited _ a b => decide (a = ascii "string" ∧ b = ascii "string")
  | .prototypes => true
  | .instances a b c d => decide (a = ascii "string" ∧ b = ascii "string" ∧
      c = ascii "string" ∧ d = ascii "string")

def Run : Program → Prop
  | .native x _ => Executes x
  | .shadow s v .. => Executes (.shadow s v)
  | .inherited s .. => Executes (.derived s)
  | .prototypes => Prototypes
  | .instances .. => Instances

theorem executed (q : Program) : Run q := by
  cases q with
  | native | shadow | inherited => exact runs _
  | prototypes => exact prototypes
  | instances => exact instances

def approved (native : Bool) (q : Program) := native && accepted q
def Observed (native : Bool) (q : Program) :=
  native = true ∧ StackAccess.Visible .get ∧ check q ∧ Run q

theorem accepted_iff : accepted q = true ↔ check q := by
  cases q <;> simp only [accepted,check,decide_eq_true_eq]

theorem approved_iff : approved native q = true ↔ Observed native q := by
  rw [approved,Bool.and_eq_true,accepted_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a,StackAccess.visible _,b,executed _⟩,fun ⟨a,_,b,_⟩ => ⟨a,b⟩⟩

end JsProof.Test262.StackNative
