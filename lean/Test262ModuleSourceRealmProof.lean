import Test262ModuleSourceRealmRead

/-!
Check each assertion against its own realm. The four data properties
share one uniqueness proof for the post-probe heap. Constructing the
abstract base always throws, even with a different newTarget or arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRealm
open Objects Values
open GeneratorMeta (Store V str key num ascii)

def typeName (i : ObjectId) : Text :=
  if callable i then ascii "function" else ascii "object"

def Query.check : Query → Bool
  | .data f d => decide (d = f.slot.descriptor)
  | .parent i j =>
    match realm.node i with
    | some o => decide (o.prototype = some j)
    | none => false
  | .construct name => decide (name = "TypeError")
  | .accessor ty => decide (ty = typeName tagGetter)

def Query.Verified : Query → Prop
  | .data f d => (∃ o, realm.node f.holder = some o ∧ o.own f.slot.key = some d) ∧ f.Probed
  | .parent i j => Parent i j
  | .construct name => name = "TypeError" ∧
    ∀ target args h, ModuleSourceRealm.construct target args h = (.typeError,h)
  | .accessor ty => ty = typeName tagGetter ∧ TagProbed

theorem Query.verified {q : Query} (h : q.check = true) : q.Verified := by
  cases q with
  | data f d =>
    have eq : d = f.slot.descriptor := of_decide_eq_true h
    subst d
    exact ⟨f.original,f.probed⟩
  | parent i j =>
    simp only [check] at h
    split at h
    next o found => exact ⟨o,found,of_decide_eq_true h⟩
    next => contradiction
  | construct name => exact ⟨of_decide_eq_true h,never_constructs⟩
  | accessor ty => exact ⟨of_decide_eq_true h,tag_probed⟩

def Program.check (p : Program) (helper : Bool) : Bool :=
  decide (p.ctorType = typeName abstractCtor) && decide (p.query.helper = helper) && p.query.check

def decode (s : String) : Option Program := do
  Read.parse (← Modules.tokenizeModule s)

def check (helper : Bool) : List Modules.File → Bool
  | [root] =>
    match decode root.source with
    | some p => p.check helper
    | none => false
  | _ => false

structure Verified (helper : Bool) (s : String) (p : Program) : Prop where
  parsed : ∃ ts, Runtime.Lex.Scanned false true (bytes s) ts ∧ Read.parse ts = some p
  binding : Get call realm host (key "AbstractModuleSource") (.object host) 1
    (.normal (.object abstractCtor),realm)
  callableType : callable abstractCtor = true ∧ p.ctorType = typeName abstractCtor
  includes : p.query.helper = helper
  result : p.query.Verified

def Pass (helper : Bool) (files : List Modules.File) : Prop :=
  ∃ root p, files = [root] ∧ Verified helper root.source p

theorem accepted {helper s p} (read : decode s = some p) (h : p.check helper = true) :
    Verified helper s p := by
  obtain ⟨ts,scan,query⟩ := Objects.Assign.bind_some_iff.mp read
  simp only [Program.check,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact ⟨⟨ts,Modules.tokenized scan,query⟩,host_binding.1,⟨host_binding.2.1,h.1.1⟩,h.1.2,
    Query.verified h.2⟩

theorem sound {helper files} (h : check helper files = true) : Pass helper files := by
  unfold check at h
  split at h
  next root =>
    split at h
    next p read => exact ⟨root,p,rfl,accepted read h⟩
    next => contradiction
  next => contradiction

end JsProof.Test262.ModuleSourceRealm
