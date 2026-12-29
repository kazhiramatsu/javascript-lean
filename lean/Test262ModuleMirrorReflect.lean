import Test262ModuleMirrorSyntax
import Test262ModuleDeferred

/-!
Reflect operations that do not demand the export list, and the
non-mutating verification path for @@toStringTag. For a Symbol key
propertyHelper skips for-in. Its assignment and deletion probes both
fail, leaving the original descriptor and evaluation state unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleMirror
open ModuleLive ModuleNamespace
open ModuleDeferred (Cell Linked Action next finish)

def deferredTag : Descriptor := ⟨string "Deferred Module",false,false,false⟩

structure TagResult where
  desc : Option Descriptor
  initial : V
  set : Bool
  value : V
  deleted : Bool
  present : Bool
  final : Option Descriptor
  deriving Repr, DecidableEq

def tagTests (m : Linked σ) : Action σ TagResult :=
  next (ModuleDeferred.own m .tag) fun desc =>
  next (ModuleDeferred.get m .tag) fun initial =>
  next (ModuleDeferred.setKey m .tag (string "replacement")) fun wrote =>
  next (ModuleDeferred.get m .tag) fun current =>
  next (ModuleDeferred.deleteKey m .tag) fun deleted =>
  next (ModuleDeferred.has m .tag) fun present =>
  next (ModuleDeferred.own m .tag) fun last =>
    finish ⟨desc,initial,wrote,current,deleted,present,last⟩

def expectedTag (d : Descriptor) : TagResult :=
  ⟨some d,d.value,d.writable,d.value,d.configurable,true,some d⟩

theorem cold (m : Linked σ) (s : Cell σ) :
    tagTests m s = (.ok (expectedTag deferredTag),s) := rfl

theorem stable {d} (h : deferredTag = d) (m : Linked σ) (s : Cell σ) :
    tagTests m s = (.ok (expectedTag d),s) ∧ d.enumerable = false := by
  cases h
  exact ⟨cold _ _,rfl⟩

/-- The presence of an internal method is independent of a property
    named call or constructor. The projection only needs the negative
    branch at a namespace value. -/
def callSlot : V → Bool
  | .callable .. => true
  | _ => false

def constructSlot : V → Bool
  | .callable _ _ (.generator _) => false
  | .callable .. => true
  | _ => false

def requireMethod (slot : V → Bool) (v : V) : Except Runtime.Error Unit :=
  if slot v then .ok () else .error .typeError

def Shape.reflects (q : Shape) (owner : String) : Prop :=
  let ns := V.space owner
  string ns.typeName = .scalar q.typeName ∧
  extensible owner = false ∧ V.scalar (.flag (preventExtensions owner)) = V.scalar q.prevent ∧
  prototype owner = .scalar q.proto ∧
  setPrototype owner false false = yes (.scalar q.change) ∧
  setPrototype owner false true = yes (.scalar q.preserve) ∧
  requireMethod callSlot ns = .error .typeError ∧
  requireMethod constructSlot ns = .error .typeError

-- A hand-written discriminator keeps the decision reducible by the
-- kernel, including the failure branch for the two invocation probes.
private def outcomes {α : Type} [DecidableEq α] :
    DecidableEq (Except Runtime.Error α)
  | .ok a,.ok b => decidable_of_iff (a = b) ⟨congrArg _,Except.ok.inj⟩
  | .error a,.error b => decidable_of_iff (a = b) ⟨congrArg _,Except.error.inj⟩
  | .ok _,.error _ | .error _,.ok _ => .isFalse (by intro h; cases h)

instance (q owner) : Decidable (Shape.reflects q owner) := by
  letI := @outcomes V inferInstance
  letI := @outcomes Unit inferInstance
  unfold Shape.reflects
  infer_instance

theorem cannot_invoke (owner) :
    requireMethod callSlot (.space owner) = .error .typeError ∧
    requireMethod constructSlot (.space owner) = .error .typeError := ⟨rfl,rfl⟩

end JsProof.Test262.ModuleMirror
