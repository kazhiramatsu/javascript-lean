import Test262ErrorRenderGeneric
import Test262ErrorRenderTag

/-!
The source's comparison values are retained. A successful decision includes execution against arbitrary getter and string-conversion operations for text-only data. Multiple generic calls share one ordinary heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

inductive Claim where
  | same (s : Text)
  | nameAndText (n s : Text)
  | defined
  deriving Lean.ToExpr

def Claim.agrees (x : Input) : Claim → Prop
  | .same s => x.answer = s
  | .nameAndText n s => x.title = n ∧ x.answer = s
  | .defined => text x.answer ≠ .undef

instance (x : Input) (c : Claim) : Decidable (c.agrees x) := by
  cases c <;> unfold Claim.agrees <;> infer_instance

inductive Program where
  | instanceCall (x : Input) (c : Claim)
  | generic (checks : List Assertion)
  | changeMethod (construct : Bool) (before after : Text)
  | prototype (expected : Text)
  deriving Lean.ToExpr

def approved : Program → Bool
  | .instanceCall x claim => x.valid && decide (claim.agrees x)
  | .generic checks => !checks.isEmpty && all checks
  | .changeMethod _ a b => decide (a = defaultName ∧ b = ascii "[object Error]")
  | .prototype expected => decide (expected = ascii "[object Object]")

def Invoked (x : Input) : Prop :=
  ∀ op call,
    create call initial true x.message = some (5,x.fresh) ∧ initial.node 5 = none ∧
    x.fresh.node 5 = some (make 1 x.message) ∧ ownsData x.ready 5 = true ∧ Changed x call ∧
    Get call x.ready 5 nameKey (.object 5) x.ready.nodes.length (.normal (text x.title),x.ready) ∧
    Get call x.ready 5 toStringKey (.object 5) 2 (.normal (.object 2),x.ready) ∧
    ErrorText.Invoked op call x.ready (.object 5) (.normal (text x.answer),x.ready)

theorem invoked {x : Input} (valid : x.valid = true) : Invoked x := by
  intro op call
  obtain ⟨constructed,fresh,node,data,change⟩ := made x true call
  exact ⟨constructed,fresh,node,data,change,read_title x call,inherited x call,
    ErrorText.invoke_iff.mp (normal x valid op call)⟩

def Observed : Program → Prop
  | .instanceCall x claim => x.valid = true ∧ claim.agrees x ∧ Invoked x
  | .generic checks => (!checks.isEmpty) = true ∧ all checks = true ∧
      ∃ t, Sequence initial checks t ∧ t.nodes.length = 5 + checks.length
  | .changeMethod construct a b =>
    a = defaultName ∧ b = ascii "[object Error]" ∧ RenderedTwice construct a b
  | .prototype expected =>
    expected = ascii "[object Object]" ∧ ownsData tagged 1 = false ∧
    Objects.Properties.Allowed errorPrototype.extensible (errorPrototype.own Tagging.tagKey) fields nullTag ∧
    ∀ call, Tagging.Describes (tags call) tagged (.object 1) (.normal (text expected),tagged)

theorem approved_iff : approved p = true ↔ Observed p := by
  cases p with
  | instanceCall x c =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun a => ⟨a.1,a.2,invoked a.1⟩,fun ok => ⟨ok.1,ok.2.1⟩⟩
  | generic checks =>
    rw [approved,Bool.and_eq_true]
    constructor
    · rintro ⟨nonempty,ok⟩
      obtain ⟨t,seq⟩ := visited (h:=initial) ok ⟨rfl,rfl⟩
      exact ⟨nonempty,ok,t,seq,seq.growth⟩
    · exact fun ok => ⟨ok.1,ok.2.1⟩
  | changeMethod construct a b =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,switched _⟩
    · exact fun ok => ⟨ok.1,ok.2.1⟩
  | prototype expected =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,(no_error_data noGetters).2.1,fun call => (no_error_data call).2.2.2.2⟩
    · exact fun ok => ok.1

end JsProof.Test262.ErrorRender
