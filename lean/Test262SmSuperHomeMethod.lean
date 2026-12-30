import Test262SmSuperHomeRead

/-!
Method definition and an ordinary strict super call. The same theorem works for every supplied this value, including a symbol or a nullish value. Neither method invocation boxes primitives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

def putMethod (o : Object) (name : String) (id : Nat) :=
  o.put (key name) (ClassDefinition.method id)

def addMethod (h : Store) (i : Nat) (o : Object) (name : String) (arity : Nat) :=
  let t := (h.allocate (fn 1 name arity)).2
  t.setNode i (putMethod o name h.nodes.length)

structure Creates (h : Store) (i : Nat) (o : Object) (name : String)
    (arity : Nat) (t : Store) : Prop where
  slot : h.node i = some o
  fresh : h.node h.nodes.length = none
  function : (h.allocate (fn 1 name arity)).2.node h.nodes.length = some (fn 1 name arity)
  effect : ClassDefinition.Defined (h.allocate (fn 1 name arity)).2 i (key name)
    (ClassDefinition.method h.nodes.length) t

theorem creates {h t : Store} {i n o name}
    (node : h.node i = some o) (absent : o.own (key name) = none) (open_ : o.extensible = true)
    (eq : addMethod h i o name n = t) : Creates h i o name n t := by
  cases eq
  exact ⟨node,h.allocate_fresh (fn 1 name n),h.node_allocate _,
    ClassDefinition.creates (Heap.allocate_preserves node _) absent open_⟩

def plan (parent ctor : Nat) : SmSuperDispatch.Plan :=
  ⟨ctor,fun i => if i = parent then some true else none,TargetSuper.build TargetSuper.noBody⟩

abbrev Constructed (parent ctor : Nat) (h t : Store) :=
  SmSuperDispatch.Invoked (plan parent ctor) .explicit [] ctor ⟨h,none⟩
    (.normal h.nodes.length,⟨t,some h.nodes.length⟩)

theorem construct {parent ctor name proto} {h t : Store}
    (node : h.node ctor = some (TargetSuper.constructor name 0 parent proto))
    (eq : enter h proto = t) : Constructed parent ctor h t := by
  have choice : SmSuperDispatch.Resolves (plan parent ctor) ⟨h,none⟩ parent true := by
    refine ⟨_,node,rfl,?_⟩
    change (if parent = parent then some true else none) = _
    rw [ite_eq_left rfl]
  have get : Get deny h ctor (key "prototype") (.object ctor) h.nodes.length
      (.normal (.object proto),h) :=
    ⟨_,Search.mono (.own (n:=0) node rfl) (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)),.data⟩
  have invoke : (plan parent ctor).construct h parent [] ctor = some (h.nodes.length,t) := by
    change TargetSuper.build TargetSuper.noBody h parent [] ctor = _
    unfold TargetSuper.build FunctionNew.Base.construct
    rw [get_iff.mp get,← eq]
    rfl
  exact SmSuperDispatch.forwards choice invoke .explicit

def raw (b : Nat) (field : String) (self : V) : SuperRef.Pending := ⟨.object b,str field,self⟩
def location (b : Nat) (field : String) (self : V) : SuperRef.Location :=
  ⟨.object b,key field,self⟩

structure Dispatch (h : Store) (home b : Nat) (field : String) (f : Nat) (self : V) : Prop where
  strictOuter : ∀ box global, ArrayCallback.bindThis box global true h self = some (self,h)
  resolved : SuperRef.resolve home (constant self) (constant (str field)) h =
    some (.normal (raw b field self),h)
  read : SuperRef.read hooks h (raw b field self) =
    some (.normal (location b field self,.object f),h)
  underlying : Get deny h b (key field) self 1 (.normal (.object f),h)
  strictInner : ∀ box global, ArrayCallback.BindsThis box global h true self self h

theorem dispatch {h : Store} {home b f} {o a : Object} {field : String}
    (atHome : h.node home = some o) (parent : o.prototype = some b)
    (base : h.node b = some a) (own : a.own (key field) = some (ClassDefinition.method f))
    (self : V) : Dispatch h home b field f self := by
  have got : Get deny h b (key field) self 1 (.normal (.object f),h) :=
    ⟨_,.own base own,.data⟩
  have enough := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt base)
  refine ⟨fun _ _ => rfl, SuperRef.resolved.mpr ⟨h,o,rfl,rfl,?_⟩,
    SuperRef.normal_read.mpr ⟨b,h,key field,h,rfl,rfl,?_,rfl⟩,got,fun _ _ => .exactValue⟩
  · exact ⟨atHome,by rw [parent];rfl⟩
  · exact ⟨_,Search.mono (.own base own) enough,.data⟩

theorem Dispatch.call {h : Store} {home b field f self}
    (d : Dispatch h home b field f self)
    (invoke : Store → V → V → Option (Outcome Unit V)) :
    SuperRef.call hooks home (constant self) (constant (str field)) invoke h =
      invoke h (.object f) self := by
  obtain ⟨_,resolved,read,_,_⟩ := d
  unfold SuperRef.call
  rw [resolved]
  change Compound.chain (SuperRef.read hooks h (raw b field self)) _ = _
  rw [read]
  rfl

end JsProof.Test262.SmSuperHome
