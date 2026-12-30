import Test262SmSuperProxyMissing

/-!
Represent each Proxy, its handler and the original class as separate objects. Reading the frozen class prototype through the handler's actual get operation rejects every numeric report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)
open SmSuperDispatch (Form)
open Objects.Proxies
open FunctionNew (ordinary)

def handler : Object := {prototype:=some 0,properties:=[(key "get",.fresh (.object 10))]}

def wrap (h : Store) (name : String) :=
  let t := TargetSuper.fresh ⟨12,some 11⟩ name 0 h
  ((t.allocate handler).2.allocate {}).2

def explicit (p : Program) := wrap (withArgs p) p.explicit
def implicit (p : Program) := wrap (explicit p) p.implicit

-- Distinct live proxy slots. Only identities actually allocated by the
-- surrounding expression can be supplied to a query.
def links : Forward.Links Unit := fun _ i =>
  match i with
  | 17 => .live 15 16
  | 21 => .live 19 20
  | _ => .ordinary

def eligible : Forward.Enabled Unit := fun _ i => decide (i = 10)

def method (name : String) := Forward.ordinaryLookup deny eligible (key name)

-- Only the prototype read occurs. A different key would take a Reflect.get
-- branch, whose full semantics this fragment deliberately does not use.
def trap (n : Nat) (h : Store) (fn : Nat) (receiver : V)
    (args : List V) : Option (Outcome Unit V) := do
  let .object owner := receiver | none
  let [.object target,k,.object proxy] := args | none
  guard (fn = 10)
  guard (links h proxy = .live target owner)
  guard (Properties.same k (str "prototype"))
  pure (.normal (num n),h)

def query (n : Nat) : Forward.Queries Unit where
  links := links
  readMethod := method "get"
  hasMethod _ _ := none
  accessors := deny
  trap := trap n

def read (n : Nat) (h : Store) (proxy : Nat) :=
  Forward.read (query n) (key "prototype") (.object proxy) 1 h proxy

theorem actual_trap {h proxy target owner} (live : links h proxy = .live target owner) (n : Nat) :
    (query n).trap h 10 (.object owner)
      [.object target,Presence.keyValue (key "prototype"),.object proxy] = some (.normal (num n),h) := by
  refine repack (x:=()) rfl (repack (x:=()) ?_ (repack (x:=()) rfl rfl))
  rw [live]
  simp only [guard,↓reduceIte]
  rfl

-- SameValue fails for every Number and every object-valued immutable
-- data descriptor, even if the number happens to equal the object's id.
theorem mismatch {k o id b} (found : Object.own o k = some (.data (.object id) false b false))
    (n : Nat) : Proxies.honorsRead (num n) (o.own k) = false := by
  rw [found,Proxies.honorsRead];rfl

structure Live (h : Store) (proxy target owner proto : Nat) : Prop where
  proxySlot : h.node proxy = some {}
  ownerSlot : h.node owner = some handler
  linked : links h proxy = .live target owner
  ordinary : links h target = .ordinary
  capable : ClassDefinition.Constructible (.proxy .ordinary)
  targetSlot : ∃ o, h.node target = some o ∧ o.prototype = some 12 ∧
    o.own (key "prototype") = some (.data (.object proto) false false false)
  get : Get deny h owner (key "get") (.object owner) h.nodes.length (.normal (.object 10),h)
  construct : Get deny h owner (key "construct") (.object owner) h.nodes.length (.normal .undef,h)

theorem Live.selected {h proxy target owner proto} (ok : Live h proxy target owner proto) (n : Nat) :
    read n h proxy = some (.typeError,h) := by
  obtain ⟨o,found,_,frozen⟩ := ok.targetSlot
  have picked : (query n).readMethod h owner = some (.normal (some 10),h) :=
    repack (get_iff.mp ok.get) rfl
  have observed := Forward.selected_get (n:=0) (q:=query n) (k:=key "prototype")
    (self:=.object proxy) ok.linked picked ok.ordinary (actual_trap ok.linked n) found
  rw [mismatch frozen] at observed
  exact observed

theorem Live.absent {h proxy target owner proto} (ok : Live h proxy target owner proto) :
    method "construct" h owner = some (.normal none,h) :=
  repack (get_iff.mp ok.construct) rfl

theorem wrap_shape (h : Store) (x : String) :
    let i := h.nodes.length
    let t := wrap h x
    t.nodes.length = i + 4 ∧ t.node (i+3) = some {} ∧ t.node (i+2) = some handler ∧
    t.node (i+1) = some (TargetSuper.constructor x 0 12 i) ∧
    ∀ j o, h.node j = some o → t.node j = some o := by
  let cls := TargetSuper.fresh ⟨12,some 11⟩ x 0 h
  have alias := TargetSuper.materialized ⟨12,some 11⟩ x 0 h
  have size : cls.nodes.length = h.nodes.length+2 := by
    simp only [cls,TargetSuper.fresh,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  have more : (cls.allocate handler).2.nodes.length = h.nodes.length+3 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil,size]
  have added := (cls.allocate handler).2.node_allocate {}
  have old := Heap.allocate_preserves (cls.node_allocate handler) {}
  change ((cls.allocate handler).2.allocate {}).2.node (cls.allocate handler).2.nodes.length = _ at added
  change ((cls.allocate handler).2.allocate {}).2.node cls.nodes.length = _ at old
  rw [more] at added
  rw [size] at old
  refine ⟨?_,added,old,Heap.allocate_preserves (Heap.allocate_preserves alias.2.2.2.1 handler) {},
    fun _ _ present => Heap.allocate_preserves (Heap.allocate_preserves (alias.2.2.2.2 _ _ present) handler) {}⟩
  change ((cls.allocate handler).2.nodes ++ [({prototype:=none} : Object)]).length = _
  rw [List.length_append,more];rfl

theorem wrapped {h : Store} (x : String) {i}
    (len : h.nodes.length = i) (root : h.node 0 = some FunctionNew.root)
    (live : links (wrap h x) (i+3) = .live (i+1) (i+2))
    (base : links (wrap h x) (i+1) = .ordinary) :
    Live (wrap h x) (i+3) (i+1) (i+2) i := by
  have info := wrap_shape h x
  dsimp only at info
  rw [len] at info
  obtain ⟨size,new,handle,target,keep⟩ := info
  refine ⟨new,handle,live,base,.proxy .ordinary,⟨_,target,rfl,rfl⟩,?_,?_⟩
  · rw [size];exact ⟨_,.own handle rfl,.data⟩
  · rw [size];exact ⟨none,.parent handle rfl rfl (.missing (keep _ _ root) rfl rfl),.absent⟩

theorem first_live (p : Program) : Live (explicit p) 17 15 16 14 :=
  wrapped (h:=withArgs p) p.explicit rfl rfl rfl rfl

theorem second_live (p : Program) : Live (implicit p) 21 19 20 18 :=
  wrapped (h:=explicit p) p.implicit (wrap_shape (withArgs p) p.explicit).1
    ((wrap_shape (withArgs p) p.explicit).2.2.2.2 _ _ rfl) rfl rfl

end JsProof.Test262.SmSuperProxy
