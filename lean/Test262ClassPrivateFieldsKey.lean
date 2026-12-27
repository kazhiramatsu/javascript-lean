import Test262ClassPrivateFieldsReady

/-!
ClassDefinitionEvaluation establishes private names for the whole
body before any computed name executes. Evaluating a preceding
private declaration may create a closure or record an initializer.
It does not install an instance slot on the surrounding global object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

def globalId := ClassPrivateBase.standard.nodes.length
def realm := (ClassPrivateBase.standard.allocate {}).2

def poison : Classes.Body := { result := .raiseHarness [] }

def Element.item : Element → Classes.Element
  | .privateField d => CompoundPrivate.field "f" true d
  | .getter => CompoundPrivate.method "f" .getter poison
  | .method => CompoundPrivate.method "m" .hidden poison

def Early.prepare (p : Early) : Option (ObjectId × World) := do
  let (layout,h) ← Classes.links realm none
  let (_,t) ← if p.before then layout.add h p.member.item else some (layout,h)
  return (layout.ctor,t)

/-- self captures Script this. A bare callback call supplies undefined,
which a non-strict ordinary function replaces with the global object. -/
def Early.base (strict : Bool) (p : Early) : V :=
  if p.global || !strict then .object globalId else .undef

def Element.action (m : Element) (call : Classes.Apply) (h : World)
    (i owner : ObjectId) : Option Classes.Computed :=
  let a : Address := ⟨i,owner,m.label⟩
  match m with
  | .method => Classes.privateCall call h a .undef
  | _ => Classes.privateRead call h a

def Early.reference (strict : Bool) (p : Early) (call : Classes.Apply)
    (owner : ObjectId) (h : World) : Option Classes.Computed := do
  let obj ← Lineage.coerce ClassPrivateBase.realm h (p.base strict)
  obj.bind fun i t => p.member.action call t i owner

def NoReceiver (strict : Bool) (p : Early) (h : World) (owner : ObjectId) :=
  (p.base strict = .undef ∧
    Lineage.coerce ClassPrivateBase.realm h (p.base strict) = some (.typeError,h)) ∨
  (p.base strict = .object globalId ∧
    Lineage.coerce ClassPrivateBase.realm h (p.base strict) = some (.normal globalId,h) ∧
    h.node globalId = some {} ∧
    Classes.findSlot h ⟨globalId,owner,p.member.label⟩ = none)

variable {strict : Bool} {p : Early} {owner : ObjectId} {h : World}

theorem Early.prior (p : Early) :
    ∃ owner h, p.prepare = some (owner,h) ∧ h.extra.slots = [] ∧ h.node globalId = some {} := by
  obtain ⟨_,first,member,_⟩ := p
  cases first <;> cases member <;> exact ⟨_,_,rfl,rfl,rfl⟩

theorem captured_self (p : Early) (strict : Bool) (self : p.global = true) :
    p.base strict = .object globalId := by rw [Early.base,self];rfl

theorem callback (p : Early) (localThis : p.global = false) :
    p.base true = .undef ∧ p.base false = .object globalId := by
  rw [Early.base,Early.base,localThis]
  exact ⟨rfl,rfl⟩

theorem unbranded (start : p.prepare = some (owner,h)) (strict : Bool) :
    NoReceiver strict p h owner := by
  obtain ⟨_,_,entry,empty,live⟩ := p.prior
  cases Option.some.inj (entry.symm.trans start)
  unfold NoReceiver Early.base
  split
  · exact .inr ⟨rfl,rfl,live,by rw [Classes.findSlot,empty];rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem NoReceiver.abrupt (bad : NoReceiver strict p h owner)
    (call : Classes.Apply) : p.reference strict call owner h = some (.typeError,h) := by
  rcases bad with ⟨_,failed⟩ | ⟨_,boxed,_,missing⟩
  · rw [Early.reference,failed];rfl
  · rw [Early.reference,boxed]
    change p.member.action call h globalId owner = _
    have denied := Classes.wrong_brand call h _ .undef missing
    unfold Element.action
    split
    · exact denied.2.2
    · exact denied.1
end JsProof.Test262.ClassPrivateFields
