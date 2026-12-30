import ObjectIntlGetString
import ObjectAssign

/-!
ECMA-402 (2026) §§9.2.8–10 and ECMA-262 GetOptionsObject.
FilterLocales and legacy services use CoerceOptionsToObject. A primitive
other than null is not enough to prove that these operations failed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
structure Site where
  owner : Service
  supportedLocales : Bool := false
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.allowed (site : Site) : Bool :=
  match site.owner with
  | .display | .duration | .list | .relative | .segmenter => true
  | _ => false

def Site.required (site : Site) := !site.supportedLocales && decide (site.owner = .display)
def Site.coerces (site : Site) := site.supportedLocales || decide (site.owner = .relative)

def Site.schedule (site : Site) :=
  if site.supportedLocales then [field "localeMatcher"] else keys site.owner

def Site.choices (site : Site) (k : Key) : Option (List String) :=
  if site.supportedLocales then
    if k = field "localeMatcher" then some ["lookup","best fit"] else none
  else if site.owner = .duration ∧ k = field "style" then
    some ["long","short","narrow","digital"]
  else memberChoices site.owner k

def Site.rejects (site : Site) : Value → Bool
  | .primitive .undef => site.required
  | .primitive .null => true
  | .object _ => false
  | _ => !site.coerces

variable {S : Type}
def Site.prepare (site : Site) (ops : Assign.Ops S) (h : Heap S) :
    Value → Option (Assign.Trace S ObjectId)
  | .primitive .undef =>
    if site.required then some ⟨.typeError,h,[]⟩ else
      let (i,t) := h.allocate {}
      some ⟨.normal i,t,[]⟩
  | .object i => some ⟨.normal i,h,[]⟩
  | v => if site.coerces then (Assign.toObject v).run ops h else some ⟨.typeError,h,[]⟩

variable {site : Site} {v : Value}

theorem Site.denied (yes : site.rejects v = true) (ops : Assign.Ops S) (h : Heap S) :
    site.prepare ops h v = some ⟨.typeError,h,[]⟩ := by
  cases v with
  | object => cases yes
  | symbol =>
    change (!site.coerces) = true at yes
    rw [Bool.not_eq_true'] at yes
    unfold prepare
    rw [yes]; rfl
  | primitive d =>
    cases d with
    | undef =>
      change site.required = true at yes
      rw [prepare,yes]
      rfl
    | null =>
      unfold prepare
      cases site.coerces <;> rfl
    | _ =>
      change (!site.coerces) = true at yes
      rw [Bool.not_eq_true'] at yes
      unfold prepare
      rw [yes]; rfl

theorem Site.empty (notRequired : site.required = false)
    (ops : Assign.Ops S) (h : Heap S) :
    site.prepare ops h .undef =
      some ⟨.normal h.nodes.length,(h.allocate {}).2,[]⟩ := by
  rw [Value.undef,prepare,notRequired]
  rfl

theorem Site.object (site : Site) (ops : Assign.Ops S) (h : Heap S) (i : ObjectId) :
    site.prepare ops h (.object i) = some ⟨.normal i,h,[]⟩ := rfl

end JsProof.Objects.Intl.Options
