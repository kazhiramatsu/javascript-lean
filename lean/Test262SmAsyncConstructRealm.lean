import Test262SmCompileOrder
import Test262SmAwaitParamsGoal
import Test262GeneratorArityFormals

/-!
ECMA-262 (2025) §27.7. The intrinsic AsyncFunction constructor inherits from Function. Its ordinary prototype object inherits from Function.prototype. Created async functions only inherit constructor and have no own prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open GeneratorMeta (fn hidden link tagged functionCtor functionProto)
open TryCatch (calls)

abbrev ctor := 11
abbrev proto := 12

def constructor := fn functionCtor "AsyncFunction" 1 [link proto false]
def parent : Object :=
  {prototype := some functionProto,properties := [hidden "constructor" (.object ctor),tagged "AsyncFunction"]}

def initial : World :=
  ⟨GeneratorMeta.intrinsicHeap.nodes ++ [constructor,parent],{}⟩

structure Ready (h : World) : Prop where
  ctorPresent : h.node ctor = some constructor
  parentPresent : h.node proto = some parent

theorem roots : Ready initial := ⟨rfl,rfl⟩

theorem Ready.graph (ok : Ready h) :
    constructor.prototype = some functionCtor ∧ parent.prototype = some functionProto ∧
    constructor.own (key "prototype") = some (.data (.object proto) false false false) ∧
    parent.own (key "constructor") = some (.data (.object ctor) false false true) ∧
    Get calls h ctor (key "name") (.object ctor) 1 (.normal (str "AsyncFunction"),h) ∧
    Get calls h ctor (key "length") (.object ctor) 1 (.normal (num 1),h) ∧
    Get calls h ctor (key "prototype") (.object ctor) 1 (.normal (.object proto),h) ∧
    Get calls h proto (key "constructor") (.object proto) 1 (.normal (.object ctor),h) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · exact ⟨some ⟨_,_⟩,.own ok.ctorPresent rfl,.data⟩
  · exact ⟨some ⟨_,_⟩,.own ok.ctorPresent rfl,.data⟩
  · exact ⟨some ⟨_,_⟩,.own ok.ctorPresent rfl,.data⟩
  · exact ⟨some ⟨_,_⟩,.own ok.parentPresent rfl,.data⟩

def closure (name : String) (n : Nat) := fn proto name n

def next (h : World) (name : String) (n : Nat) := (h.allocate (closure name n)).2

theorem Ready.after (ok : Ready h) (name n) : Ready (next h name n) :=
  ⟨Heap.allocate_preserves ok.ctorPresent _,Heap.allocate_preserves ok.parentPresent _⟩

def Record (h t : World) (name : String) (n i : Nat) :=
  i = h.nodes.length ∧ h.node i = none ∧ t.node i = some (closure name n) ∧
  (closure name n).prototype = some proto ∧
  (closure name n).own (key "prototype") = none ∧
  (closure name n).own (key "length") = some (.data (num n) false false true) ∧
  (closure name n).own (key "name") = some (.data (str name) false false true) ∧
  Get calls t i (key "constructor") (.object i) 2 (.normal (.object ctor),t) ∧
  Get calls t i (key "length") (.object i) 1 (.normal (num n),t) ∧
  t = next h name n

theorem Ready.allocate (ok : Ready h) (name n) :
    Record h (next h name n) name n h.nodes.length := by
  have f : (next h name n).node h.nodes.length = some (closure name n) := h.node_allocate _
  refine ⟨rfl,h.allocate_fresh (closure name n),f,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · exact ⟨some ⟨_,_⟩,.parent f rfl rfl (.own (ok.after name n).parentPresent rfl),.data⟩
  · exact ⟨some ⟨_,_⟩,.own f rfl,.data⟩

theorem Record.frame (ok : Record h t name n i) :
    t.nodes.length = i+1 ∧ (Ready h → Ready t) ∧
    ∀ id obj, h.node id = some obj → t.node id = some obj := by
  obtain ⟨rfl,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨by simp only [next,Heap.allocate,List.length_append,List.length_cons,List.length_nil],
    fun ready => ready.after _ _,fun _ _ seen => Heap.allocate_preserves seen _⟩

end JsProof.Test262.SmAsyncConstruct
