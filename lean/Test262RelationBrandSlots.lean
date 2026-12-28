import Test262RelationBrandSyntax
import ObjectAssignPlan

/-!
§§7.3.26 and 9.2.1.2. Private names are resolved lexically, then found only on the exact receiver. Ordinary string keys use prototype-aware descriptor search. The hidden operation returns a Boolean without applying a private getter or method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

def frame (kind : Kind) (owner : ObjectId) : Scope :=
  let hidden : Classes.PrivateScope.Hidden := match kind with
    | .field => .field .undef
    | .method => .method (.constant .undef)
    | .accessor => .getter (.constant .undef)
  ⟨owner,[⟨false,kind.label,.hidden hidden⟩]⟩

theorem declares (k : Kind) (id : ObjectId) :
    Classes.PrivateScope.declares (frame k id).entries k.label = true := by
  cases k <;> rfl

inductive Gate where
  | ordinary
  | hidden (kind : Kind) (env : List Scope)

def found (h : Store) (receiver : ObjectId) (label : String) (env : List Scope) :
    Option Bool := do
  let name ← resolve label env
  pure (Classes.findSlot h ⟨receiver,name.owner,label⟩).isSome

def membership (h : Store) (receiver : ObjectId) : Gate → Option Bool
  | .ordinary => do
    let hit ← search h receiver (.string []) h.nodes.length
    pure hit.isSome
  | .hidden k scopes => found h receiver k.label scopes

def Checked (h : Store) (receiver : ObjectId) (gate : Gate) (answer : Bool) : Prop :=
  match gate with
  | .ordinary => ∃ hit, Search h receiver (.string []) h.nodes.length hit ∧ answer = hit.isSome
  | .hidden k scopes => ∃ name, Resolves k.label scopes name ∧
      answer = (Classes.findSlot h ⟨receiver,name.owner,k.label⟩).isSome

theorem membership_iff {h receiver gate answer} :
    membership h receiver gate = some answer ↔ Checked h receiver gate answer := by
  cases gate with
  | ordinary =>
    constructor
    · intro ok
      obtain ⟨hit,r,result⟩ := Assign.bind_some_iff.mp ok
      cases result
      exact ⟨hit,search_iff.mpr r,rfl⟩
    · rintro ⟨hit,r,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨hit,r.run,rfl⟩
  | hidden k env =>
    constructor
    · intro ok
      obtain ⟨name,r,result⟩ := Assign.bind_some_iff.mp ok
      cases result
      exact ⟨name,Classes.PrivateScope.resolves_iff.mp r,rfl⟩
    · rintro ⟨name,r,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨name,Classes.PrivateScope.resolves_iff.mpr r,rfl⟩

theorem closest (h : Store) (receiver id : ObjectId) (k : Kind) (outer : List Scope) :
    membership h receiver (.hidden k (frame k id::outer)) =
      some (Classes.findSlot h ⟨receiver,id,k.label⟩).isSome := by
  apply membership_iff.mpr
  exact ⟨_,.here (declares k id),rfl⟩

theorem installed (h : Store) (receiver id : ObjectId) (k : Kind) (s : Slot)
    (outer : List Scope) :
    membership (Classes.putSlot h ⟨receiver,id,k.label⟩ s) receiver
      (.hidden k (frame k id::outer)) = some true := by
  rw [closest,Classes.find_put]; rfl

theorem shadowed (h : Store) (receiver child parent : ObjectId) (k : Kind) (s : Slot)
    (different : child ≠ parent) (outer : List Scope) :
    membership (Classes.putSlot h ⟨receiver,parent,k.label⟩ s) receiver
      (.hidden k (frame k child::frame k parent::outer)) =
      some (Classes.findSlot h ⟨receiver,child,k.label⟩).isSome := by
  rw [closest,Classes.different_class h receiver child parent k.label different]

theorem not_inherited (h : Store) (receiver parent id : ObjectId) (k : Kind) (s : Slot)
    (other : receiver ≠ parent) (outer : List Scope) :
    membership (Classes.putSlot h ⟨parent,id,k.label⟩ s) receiver
      (.hidden k (frame k id::outer)) =
      some (Classes.findSlot h ⟨receiver,id,k.label⟩).isSome := by
  rw [closest,Classes.different_receiver h receiver parent id k.label other]

theorem getter_not_read {h : Store} {receiver id fn : ObjectId} {k : Kind}
    (getter : Classes.findSlot h ⟨receiver,id,k.label⟩ = some (.getter fn))
    (outer : List Scope) (invoke : Classes.Apply) :
    membership h receiver (.hidden k (frame k id::outer)) = some true ∧
    Classes.privateRead invoke h ⟨receiver,id,k.label⟩ = invoke fn receiver .undef h := by
  constructor
  · rw [closest,getter]; rfl
  · rw [Classes.privateRead,getter]

theorem method_not_called {h : Store} {receiver id fn : ObjectId} {k : Kind}
    (method : Classes.findSlot h ⟨receiver,id,k.label⟩ = some (.method fn))
    (outer : List Scope) (invoke : Classes.Apply) (v : Datum) :
    membership h receiver (.hidden k (frame k id::outer)) = some true ∧
    Classes.privateCall invoke h ⟨receiver,id,k.label⟩ v = invoke fn receiver v h := by
  constructor
  · rw [closest,method]; rfl
  · rw [Classes.privateCall,method]

end JsProof.Test262.RelationBrand
