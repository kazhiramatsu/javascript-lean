import Test262ClassShapeCalls

/-!
Evaluate the left base first, including a fresh allocation or a real
prototype Get. Key conversion follows that evaluation. A derived class
can be inspected but this profile never invokes its constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

def Scope.owns (s : Scope) (h : World) (owner : String) : Bool :=
  decide (s.declaration.name = owner ∧ ObjectBox.lookup h owner = some (.object s.layout.ctor))

def Scope.receiver (s : Scope) (h : World) : Receiver → Option (ObjectId × World)
  | .ctor => some (s.layout.ctor,h)
  | .proto => do
    let (v,t) ← s.read h s.layout.ctor (key "prototype")
    guard (decide (v = .object s.layout.prototype))
    return (s.layout.prototype,t)
  | .fresh => do
    guard (!s.declaration.derived)
    ClassDefault.base .empty h [] s.layout.ctor

def Received (s : Scope) (h : World) (r : Receiver) (id : ObjectId) (t : World) :=
  match r with
  | .ctor => id = s.layout.ctor ∧ h = t
  | .proto => id = s.layout.prototype ∧
      Access s h s.layout.ctor (key "prototype") (.object id) t
  | .fresh => s.declaration.derived = false ∧ ClassDefault.Built .empty h [] s.layout.ctor id t

def Scope.reference (s : Scope) (h : World) (site : Site) : Option (ObjectId × Key × World) := do
  guard (s.owns h site.owner)
  let (id,u) ← s.receiver h site.base
  let (k,t) ← site.name.resolve u
  return (id,k,t)

def Reference (s : Scope) (h : World) (site : Site) (id : ObjectId) (k : Key) (t : World) :=
  s.declaration.name = site.owner ∧ ObjectBox.lookup h site.owner = some (.object s.layout.ctor) ∧
    ∃ u, Received s h site.base id u ∧ plain.toKey u site.name.value = some (.normal k,t)

variable {s : Scope} {h t : World} {id : ObjectId} {k : Key} {r : Receiver} {site : Site}

theorem receiver_iff : s.receiver h r = some (id,t) ↔ Received s h r id t := by
  cases r with
  | ctor =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | proto =>
    constructor
    · intro ok
      obtain ⟨⟨v,_⟩,read,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at read
      exact ⟨rfl,read_iff.mp read⟩
    · rintro ⟨rfl,read⟩
      refine repack (read_iff.mpr read) ?_
      exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl
  | fresh =>
    constructor
    · intro ok
      obtain ⟨_,base,ran⟩ := unpack ok
      have n := guarded base
      rw [Bool.not_eq_true'] at n
      exact ⟨n,ClassDefault.built_iff.mp ran⟩
    · rintro ⟨base,ran⟩
      unfold Scope.receiver
      exact repack (by rw [base];rfl) (ClassDefault.built_iff.mpr ran)

theorem reference_iff :
    s.reference h site = some (id,k,t) ↔ Reference s h site id k t := by
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,found,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,index,done⟩ := unpack ok
    cases done
    obtain ⟨first,second⟩ := of_decide_eq_true (guarded valid)
    exact ⟨first,second,_,receiver_iff.mp found,resolve_iff.mp index⟩
  · rintro ⟨first,second,_,found,index⟩
    have valid : s.owns h site.owner = true := decide_eq_true ⟨first,second⟩
    unfold Scope.reference
    exact repack (by rw [valid];rfl) (repack (receiver_iff.mpr found)
      (repack (resolve_iff.mpr index) rfl))
end JsProof.Test262.ClassShape
