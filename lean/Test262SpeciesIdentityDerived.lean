import Test262SpeciesMeta
import ObjectClassHeritage

/-! Empty derived classes allocate separate constructor and prototype
objects. Lookup crosses the constructor's prototype link, keeping the
subclass as receiver for the inherited species getter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)

def speciesKey := Key.symbol Constant.species.id

def call (f : Family) : Calls Unit := fun fn receiver args h =>
  if fn = (Site.species f).getter ∧ args = [] then (.normal receiver,h) else (.typeError,h)

def heritage (f : Family) : ClassDefinition.Heritage Unit :=
  ⟨fnProto,fun i => i == f.id,fun h i => Objects.get (call f) h i (key "prototype") (.object i) 1⟩

theorem selected (f : Family) :
    Reads initial root (key f.name) (.object f.id) ∧
    Get (call f) initial f.id (key "prototype") (.object f.id) 1
      (.normal (.object f.proto),initial) ∧
    ClassDefinition.Selected (heritage f) initial (.object f.id)
      (.normal ⟨f.id,some f.proto⟩,initial) := by
  obtain ⟨ctor,_,proto⟩ := SpeciesMeta.standard f
  have lookup : Get (call f) initial f.id (key "prototype") (.object f.id) 1
      (.normal (.object f.proto),initial) := ⟨_,.own ctor proto,.data⟩
  refine ⟨?_,lookup,ClassDefinition.select_iff.mp ?_⟩
  · cases f <;> exact seen rfl
  · exact ClassDefinition.through_get (ops := heritage f) (id := f.id) (v := .object f.proto)
      (Nat.beq_refl _) (get_iff.mp lookup)

def parentId := initial.nodes.length
def childId := parentId + 1

def parentNode (f : Family) : Object :=
  {prototype := some f.proto,properties :=
    [(key "constructor",.data (.object childId) true false true)]}

def childNode (f : Family) (name : String) :=
  GeneratorMeta.fn f.id name 0 [GeneratorMeta.link parentId false]

def derived (f : Family) (name : String) :=
  ((initial.allocate (parentNode f)).2.allocate (childNode f name)).2

theorem shape (f : Family) (name : String) :
    let h := derived f name
    initial.node parentId = none ∧ initial.node childId = none ∧
    h.node parentId = some (parentNode f) ∧ h.node childId = some (childNode f name) ∧
    (parentNode f).prototype = some f.proto ∧
    (childNode f name).prototype = some f.id ∧ childId ≠ f.id := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem returns_self (f : Family) (name : String) :
    let h := derived f name
    Knows h ∧ Get (call f) h childId speciesKey (.object childId) 2
      (.normal (.object childId),h) := by
  dsimp only
  refine ⟨known rfl,?_⟩
  cases f <;> exact ⟨_,.parent rfl rfl rfl (.own rfl rfl),.getter⟩

def Lexical (name : String) :=
  ∀ strict, ∃ a b, (Env.mk SpeciesMeta.globalNode []).declare (.script strict)
    (key name) .mutable = some a ∧ a.read (.script strict) (key name) = none ∧
    a.initialize (key name) (.object childId) = some b ∧
    b.read (.script strict) (key name) = some (.object childId)

theorem lexical (name : String) : Lexical name := by
  intro strict
  exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _⟩

end JsProof.Test262.SpeciesIdentity
