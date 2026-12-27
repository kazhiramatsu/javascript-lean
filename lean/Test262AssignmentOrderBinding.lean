import Test262AssignmentOrderRealm

/-!
The with object is a live proxy with an empty target. Its only trap
logs the supplied name and returns undefined. A falsy result checks
the target invariant and immediately selects the outer binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

def boundRealm (h : World) (fallback : V) : Option World := do
  let (_,h) := propKey h "targetKey" "q"
  let (_,h) := propKey h "sourceKey" "p"
  let (_,h) ← source h
  let (_,h) ← target h
  let (proxyTarget,h) := ObjectBox.literalObject h []
  let (fn,h) := function h "handler.has" .undef
  let (handler,h) := ObjectBox.literalObject h [(key "has",fn)]
  return put (put (put h "handler" handler) "proxyTarget" proxyTarget) "defaultValue" fallback

def probe (title : Text) (x : String) (h : World) : Option (ObjectId × World) := do
  let .object handler ← ObjectBox.lookup h "handler" | none
  let .object targetId ← ObjectBox.lookup h "proxyTarget" | none
  let fn ← ObjectBox.read h handler (key "has")
  let (.normal answer,t) ← dispatch "handler" ".has" (title ++ GeneratorMeta.ascii x)
    2 h fn (.object handler) [.object targetId,str x] | none
  guard (!Objects.Properties.truthy answer)
  let o ← t.node targetId
  guard (Objects.Proxies.honorsOwn o (key x) none)
  return (targetId,t)

def resolve (title : Text) (x : String) : Expression State := fun h => do
  let (_,t) ← probe title x h
  return (.normal (← ObjectBox.lookup t x),t)

variable {title : Text} {x : String} {h t : World} {v : V}

theorem missing_binding (found : resolve title x h = some (.normal v,t)) :
    ∃ handler targetId fn o answer,
      ObjectBox.lookup h "handler" = some (.object handler) ∧
      ObjectBox.lookup h "proxyTarget" = some (.object targetId) ∧
      ObjectBox.read h handler (key "has") = some fn ∧
      dispatch "handler" ".has" (title ++ GeneratorMeta.ascii x) 2 h fn (.object handler)
        [.object targetId,str x] = some (.normal answer,t) ∧
      Objects.Properties.truthy answer = false ∧ Pushed h (title ++ GeneratorMeta.ascii x) t ∧ t.node targetId = some o ∧
      Objects.Proxies.honorsOwn o (key x) none = true ∧ ObjectBox.lookup t x = some v := by
  unfold resolve at found
  obtain ⟨⟨id,u⟩,checked,found⟩ := unpack found
  obtain ⟨_,read,done⟩ := unpack found
  cases done
  unfold probe at checked
  obtain ⟨handler,owner,checked⟩ := unpack checked
  cases handler <;> try cases checked
  obtain ⟨targetId,target_,checked⟩ := unpack checked
  cases targetId <;> try cases checked
  obtain ⟨fn,method,checked⟩ := unpack checked
  obtain ⟨⟨status,_⟩,ran,checked⟩ := unpack checked
  cases status <;> try cases checked
  rename_i answer
  obtain ⟨_,missing,checked⟩ := unpack checked
  have inactive := guarded missing
  obtain ⟨o,node,checked⟩ := unpack checked
  obtain ⟨_,invariant,last⟩ := unpack checked
  cases last
  cases fn with
  | object =>
    have effect := (dispatch_iff.mp ran).2.2.2.2
    refine ⟨_,_,_,_,_,owner,target_,method,ran,?_,effect,node,guarded invariant,read⟩
    cases truth : Objects.Properties.truthy answer with
    | false => rfl
    | true => rw [truth] at inactive;cases inactive
  | primitive | symbol =>
    unfold dispatch at ran
    obtain ⟨_,_,ran⟩ := unpack ran
    obtain ⟨_,_,ran⟩ := unpack ran
    obtain ⟨_,_,ran⟩ := unpack ran
    cases ran
end JsProof.Test262.AssignmentOrder
