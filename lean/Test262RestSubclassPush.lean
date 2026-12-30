import Test262RestSubclassLoop

/-!
For any supported heap, decompose push into the array plan and both writes. Preserve all other nodes while replacing just the fresh local array by its new contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestSubclass
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ArrayScripts (arrayProto)
open Objects.Assign (lengthKey indexKey)
open RestArguments (object capture Captured global numbers number message same)
open FunctionNew (Store deny)
open TargetSuper (fresh origin extendsFrom constructor proto lexically)

def rootProto := (RestArguments.initial.node 0).getD {}
def originProto := RestArguments.prototype

theorem fresh_set (h : Store) (a b : Object) :
    (h.allocate a).2.setNode h.nodes.length b = (h.allocate b).2 := by
  change (Heap.mk ((h.nodes ++ [a]).set h.nodes.length b) ()) = Heap.mk (h.nodes ++ [b]) ()
  rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self]
  rfl

def Clean (h : Store) :=
  h.node arrayProto = some originProto ∧ h.node 0 = some rootProto

theorem step {h : Store} {src : ObjectId} {p : Triple} (clean : Clean h)
    (live : h.node src = some (Arguments.visible 0 p.values))
    (before : List V) (n : Nat) (v : V) (small : n < 3)
    (size : n = before.length)
    (index : (Arguments.visible 0 p.values).own (indexKey n) = some (.fresh v))
    (missing : (object before).own (indexKey n) = none)
    (slot : originProto.own (indexKey n) = none)
    (top : rootProto.own (indexKey n) = none)
    (path : (ArrayEnds.insert h.nodes.length n n [v]).script =
        [.put h.nodes.length n v,.resize h.nodes.length (n+1)])
    (write : Arrays.writeElement (object before) n true (indexKey n) v =
      (true,object (before ++ [v])))
    (resize : Arrays.resize (object (before ++ [v])) (n+1) (n+1) = (true,object (before ++ [v]))) :
    Step (h.allocate (object before)).2 src h.nodes.length n before v
      (h.allocate (object (before ++ [v]))).2 := by
  have args := Heap.allocate_preserves live (object before)
  have dst := h.node_allocate (object before)
  have protoNode := Heap.allocate_preserves clean.1 (object before)
  have rootNode := Heap.allocate_preserves clean.2 (object before)
  have len : (object before).own lengthKey = some (Arrays.lengthDesc n true) := by
    rw [size];rfl
  exact ⟨small,size,⟨_,.own args (Arguments.initial_length 0 p.values),.data⟩,
    ⟨_,.own args index,.data⟩,dst,⟨_,.own dst len,.data⟩,.parent dst missing rfl
      (.parent protoNode slot rfl (.missing rootNode top rfl)),path,write,resize,
    (fresh_set ..).symm⟩

theorem copied {h : Store} {src rest : ObjectId} {p : Triple} (clean : Clean h)
    (live : h.node src = some (Arguments.visible 0 p.values))
    (array : h.node rest = some (object p.values)) :
    Copied h src rest h.nodes.length p (copy h p) := by
  have last := Heap.allocate_preserves live (object p.values)
  have kept := Heap.allocate_preserves array (object p.values)
  have done := h.node_allocate (object p.values)
  refine ⟨rfl,h.allocate_fresh (object []),?_,?_,?_,
    ⟨_,.own last (Arguments.initial_length 0 p.values),.data⟩,Nat.lt_irrefl _,
     Nat.ne_of_lt (Heap.node_lt array),full p done,full p kept,done,kept⟩
  · exact step clean live [] 0 (num p.x) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact step clean live [num p.x] 1 (num p.y) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact step clean live [num p.x,num p.y] 2 (num p.z) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl

end JsProof.Test262.RestSubclass
