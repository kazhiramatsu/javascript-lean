import Test262LiteralSuperParent

/-!
GetSuperBase depends on the current prototype of the retained home object. It is independent of a shadowing property on the receiver. Both the method and accessor paths use the actual receiver. Assignments return the right-hand value after an ordinary Set, even when the underlying setter returns something else.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Kind Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open Objects.Compound.Property (Hooks Expression)
open Objects.SuperRef (Pending Location)

def hooks : Hooks Memory where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  toKey := fun _ _ => none
  calls := calls

def constant (v : V) : Expression Memory := fun h => some (.normal v,h)

def dispatch (args : List V) (h : Store) (f self : V) : Option (Objects.Outcome Memory V) := do
  let .object id := f | none
  let (v,t) ← parent h id self args
  pure (.normal v,t)

def superCall (h : Store) (home : ObjectId) (self : V) (args : List V) :=
  Objects.SuperRef.call hooks home (constant self) (constant (str "method")) (dispatch args) h

def superRead (h : Store) (home : ObjectId) (self : V) (name : String) :=
  Objects.SuperRef.evaluate hooks home (constant self) (constant (str name)) h

def superWrite (h : Store) (strict : Bool) (home : ObjectId) (self v : V) :=
  Objects.Assignment.run
    (Objects.SuperRef.assignment hooks strict home (constant self) (constant (str "x")) (constant v)) h

variable {h t : Store} {home proto : ObjectId} {o : Object} {self v : V}

theorem resolved (hit : h.node home = some o) (edge : o.prototype = some proto)
    (self : V) (name : String) :
    Objects.SuperRef.resolve home (constant self) (constant (str name)) h =
      some (.normal ⟨.object proto,str name,self⟩,h) := by
  refine Objects.SuperRef.resolved.mpr ⟨h,o,rfl,rfl,hit,?_⟩
  rw [edge]
  rfl

theorem lookup (name : String)
    (got : Objects.Get calls h proto (key name) self h.nodes.length (.normal v,t)) :
    Objects.SuperRef.read hooks h ⟨.object proto,str name,self⟩ =
      some (.normal (⟨.object proto,key name,self⟩,v),t) :=
  Objects.SuperRef.normal_read.mpr ⟨_,_,_,_,rfl,rfl,got,rfl⟩

theorem receiver (hit : h.node home = some o) (edge : o.prototype = some proto)
    (name : String)
    (got : Objects.Get calls h proto (key name) self h.nodes.length (.normal v,t)) :
    superRead h home self name = some (.normal v,t) := by
  rw [superRead,Objects.SuperRef.evaluate,resolved hit edge]
  change Objects.Compound.chain (Objects.SuperRef.read hooks h _) _ = _
  rw [lookup name got]
  rfl

theorem after_change {s : Store} (changed : connect s home proto = some h)
    (got : Objects.Get calls h proto (key "method") self h.nodes.length (.normal v,t)) (args) :
    superCall h home self args = dispatch args t v self := by
  obtain ⟨o,hit,edge⟩ := (current changed).1
  rw [superCall,Objects.SuperRef.call,resolved hit edge]
  change Objects.Compound.chain (Objects.SuperRef.read hooks h _) _ = _
  rw [lookup _ got]
  rfl

theorem assigned (hit : h.node home = some o) (edge : o.prototype = some proto)
    (wrote : Objects.Set calls h proto (key "x") v self h.nodes.length (.normal true,t))
    (strict : Bool) : superWrite h strict home self v = some (.normal v,t) := by
  apply Objects.Assignment.run_iff.mpr
  refine Objects.Assignment.normal_iff.mpr
    ⟨_,h,h,resolved hit edge self "x",rfl,?_⟩
  change Objects.SuperRef.put hooks strict h ⟨.object proto,str "x",self⟩ v = _
  apply Objects.SuperRef.put_iff.mpr
  refine .normal (t := h) (x := proto) rfl (.normal (t := h) (x := key "x") rfl ?_)
  exact ⟨_,wrote,rfl⟩

theorem shadow {id : ObjectId} {old : V} {e c : Bool} {owner : ObjectId}
    (node : h.node id = some o) (absent : o.own (key "_x") = none)
    (extend : o.extensible = true)
    (hit : Objects.Search h id (key "_x") h.nodes.length (some ⟨owner,.data old true e c⟩))
    (valid : h.extra.valid = true) (v : V) :
    ∃ s, assign h id (key "_x") v = some s ∧
      LiteralMethod.own s id (key "_x") = some (.fresh v) ∧
      ∀ other, other ≠ id → s.node other = h.node other := by
  let obj := o.put (key "_x") (.fresh v)
  refine ⟨h.setNode id obj,?_,?_,fun _ ne => Heap.node_setNode_other h ne _⟩
  · have done : Objects.set noCalls h id (key "_x") v (.object id) h.nodes.length =
        some (.normal true,h.setNode id obj) := by
      have repl : o.replacement (key "_x") v = some (.fresh v) := by
        rw [Objects.Object.replacement,absent,extend]
        rfl
      rw [Objects.set,hit.run,Option.bind_some,Option.map_some,Objects.writeDescriptor,
        Objects.writeData,node]
      simp only [repl]
      rfl
    refine repack done ?_
    change (guard (h.extra.valid = true) >>= _) = _
    rw [valid]
    rfl
  · exact repack (Heap.node_setNode node _) (Object.own_put ..)

end JsProof.Test262.LiteralSuper
