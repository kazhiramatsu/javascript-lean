import Test262ClassFieldTrapRead

/-!
An initializer can freeze its own receiver before a property of the
same field has been defined. The failure occurs during creation of that
field. Every subsequent initializer is skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Integrity (ordinary protect)
open Objects.ClassDefinition (fill writeField)

def init (h : World) (id : ObjectId) : Initializer → Option (Outcome State V)
  | .literal d => some (.normal (.primitive d),h)
  | .freeze => Integrity.apply ordinary h (.object id) (.set .frozen)

def empty (proto : ObjectId) : Object := {prototype := some proto}

variable {h t : World} {id proto : ObjectId}

theorem froze (node : h.node id = some (empty proto)) :
    init h id .freeze = some (.normal (.object id),h.setNode id (protect .frozen (empty proto))) := by
  have uniq : (empty proto).Unique := List.Pairwise.nil
  rw [init,Integrity.apply,Integrity.run_set node uniq]
  rfl

theorem closed_denies (node : h.node id = some (protect .frozen (empty proto))) (k : Key) :
    writeField h id k (.object id) = some (.typeError,h) := by
  rw [writeField,ClassDefinition.install,Objects.Properties.applyOne,node]
  rfl

theorem stopped (node : h.node id = some (empty proto)) (k : Key)
    (rest : List (Pending Initializer)) :
    fill init id h (⟨false,k,.freeze⟩::rest) =
      some (.typeError,h.setNode id (protect .frozen (empty proto))) := by
  rw [fill]
  change Objects.Compound.chain (init h id .freeze) _ = _
  rw [froze node]
  let t := h.setNode id (protect .frozen (empty proto))
  change Objects.Compound.chain (writeField t id k (.object id)) _ = _
  rw [closed_denies (Heap.node_setNode node _)]
  rfl

def freeze (fs : List Field) : Option World := do
  let (cls,h) ← ClassStatic.blank SuperErrors.initial "Test"
  let (id,t) ← ClassDefault.base .empty (put h "Test" (.object cls.ctor)) [] cls.ctor
  let ⟨_,.freeze⟩::_ := fs | none
  let (.typeError,w) ← fill init id t (fs.map Field.pending) | none
  return w

def Frozen (fs : List Field) (w : World) :=
  ∃ cls h id t proto name rest, ClassStatic.blank SuperErrors.initial "Test" = some (cls,h) ∧
    ClassDefault.Built .empty (put h "Test" (.object cls.ctor)) [] cls.ctor id t ∧
    t.node id = some (empty proto) ∧ fs = ⟨name,.freeze⟩ :: rest ∧
    w = t.setNode id (protect .frozen (empty proto)) ∧
    init t id .freeze = some (.normal (.object id),w) ∧
    writeField w id (key name) (.object id) = some (.typeError,w) ∧
    fill init id t (fs.map Field.pending) = some (.typeError,w)

theorem empty_base {owner : ObjectId} (ok : ClassDefault.Built .empty h [] owner id t) :
    ∃ p, t.node id = some (empty p) := by
  obtain ⟨p,u,_,done⟩ := ok
  cases done
  exact ⟨p,u.node_allocate (empty p)⟩

theorem freeze_iff {fs : List Field} {w : World} : freeze fs = some w ↔ Frozen fs w := by
  constructor
  · intro ok
    obtain ⟨⟨cls,_⟩,made,ok⟩ := unpack ok
    obtain ⟨⟨i,t⟩,alloc,ok⟩ := unpack ok
    have built := ClassDefault.built_iff.mp alloc
    obtain ⟨p,node⟩ := empty_base built
    cases fs with
    | nil => cases ok
    | cons f rest =>
      obtain ⟨name,body⟩ := f
      cases body with
      | literal => cases ok
      | freeze =>
        obtain ⟨⟨result,_⟩,ran,done⟩ := unpack ok
        cases result <;> cases done
        cases Option.some.inj (ran.symm.trans (stopped node (key name) (rest.map Field.pending)))
        exact ⟨_,_,_,_,_,_,_,made,built,node,rfl,rfl,froze node,closed_denies
          (Heap.node_setNode node _) _,ran⟩
  · rintro ⟨_,_,_,_,_,_,_,made,built,_,rfl,_,_,_,ran⟩
    exact repack made (repack (ClassDefault.built_iff.mpr built) (repack ran rfl))
end JsProof.Test262.ClassFieldTrap
