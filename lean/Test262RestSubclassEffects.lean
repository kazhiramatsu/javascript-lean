import Test262RestSubclassState
import Test262RestSubclassPush

/-!
The generic push loop implements both local copies. Ordinary Set creates base and then child on the same receiver. Reads separate the two stored lists even when their elements coincide.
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

theorem base_loop (p q : Triple) : Copied (stored p q) 15 16 17 q (afterBase p q) :=
  copied (h:=stored p q) (p:=q) ⟨rfl,rfl⟩ rfl rfl

theorem child_loop (p q : Triple) : Copied (afterChild p q) 12 13 18 p (built p q) :=
  copied (h:=afterChild p q) (p:=p) ⟨rfl,rfl⟩ rfl rfl

def Effects (strict : Bool) (p q : Triple) :=
  Entered p q ∧
  Get deny (inner p q) 15 lengthKey (.object 15) 1 (.normal (num 3),inner p q) ∧
  Get deny (inner p q) 16 lengthKey (.object 16) 1 (.normal (num 3),inner p q) ∧
  Set deny (inner p q) 14 baseKey (.object 16) receiver 4 (.normal true,stored p q) ∧
  Copied (stored p q) 15 16 17 q (afterBase p q) ∧
  Get deny (afterBase p q) 12 lengthKey (.object 12) 1 (.normal (num 3),afterBase p q) ∧
  Get deny (afterBase p q) 13 lengthKey (.object 13) 1 (.normal (num 3),afterBase p q) ∧
  Set deny (afterBase p q) 14 childKey (.object 13) receiver 4 (.normal true,afterChild p q) ∧
  Copied (afterChild p q) 12 13 18 p (built p q) ∧
  GlobalVar.Placed global deny strict (built p q) slot receiver (result p q)

theorem effects (strict : Bool) (p q : Triple) : Effects strict p q :=
  ⟨entered p q,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,base_loop p q,
    get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,child_loop p q,
    GlobalVar.placed _ rfl strict⟩

def Readback (h : Store) (p q : Triple) :=
  let t := copy h p
  let u := copy t q
  Get deny h global slot (.object global) 1 (.normal receiver,h) ∧
  h.node 14 = some childInstance ∧ childInstance.prototype = some 10 ∧
  Get deny h 14 childKey receiver 1 (.normal (.object 13),h) ∧
  Get deny h 13 lengthKey (.object 13) 1 (.normal (num 3),h) ∧
  Get deny h 14 baseKey receiver 1 (.normal (.object 16),h) ∧
  Get deny h 16 lengthKey (.object 16) 1 (.normal (num 3),h) ∧
  Get deny t global slot (.object global) 1 (.normal receiver,t) ∧
  Get deny t 14 baseKey receiver 1 (.normal (.object 16),t) ∧
  all t 13 p ∧ all t 19 p ∧
  all u 16 q ∧ all u 20 q ∧
  (13 : Nat) ≠ 16 ∧ (13 : Nat) ≠ 19 ∧ (16 : Nat) ≠ 20

def field := blank.put slot (TopLevel.varProperty receiver)

theorem fin (h : Store) (p q : Triple) (globalNode : h.node global = some field)
    (a : h.node 13 = some (object p.values)) (b : h.node 16 = some (object q.values))
    (obj : h.node 14 = some childInstance) (size : h.nodes.length = 19) :
    Readback h p q := by
  have next (i : ObjectId) (o : Object) (hit : h.node i = some o) :
      (copy h p).node i = some o := Heap.allocate_preserves hit _
  have getC : field.own slot = some (TopLevel.varProperty receiver) := rfl
  have getA : childInstance.own childKey = some (.fresh (.object 13)) := rfl
  have getB : childInstance.own baseKey = some (.fresh (.object 16)) := rfl
  have len (v : Triple) : (object v.values).own lengthKey = some (Arrays.lengthDesc 3 true) := rfl
  have first : (copy h p).node h.nodes.length = some (object p.values) :=
    h.node_allocate (object p.values)
  have second : (copy (copy h p) q).node (copy h p).nodes.length = some (object q.values) :=
    (copy h p).node_allocate (object q.values)
  have wide : (copy h p).nodes.length = 20 := by
    change (h.nodes ++ [_]).length = 20
    rw [List.length_append,size];rfl
  rw [size] at first
  rw [wide] at second
  exact ⟨⟨_,.own globalNode getC,.data⟩,obj,rfl,⟨_,.own obj getA,.data⟩,
    ⟨_,.own a (len p),.data⟩,⟨_,.own obj getB,.data⟩,⟨_,.own b (len q),.data⟩,
    ⟨_,.own (next _ _ globalNode) getC,.data⟩,⟨_,.own (next _ _ obj) getB,.data⟩,
    full p (next _ _ a),full p first,full q (Heap.allocate_preserves (next _ _ b) _),
    full q second,by decide,by decide,by decide⟩

def Exposed (p q : Triple) := Readback (result p q) p q

theorem exposed (p q : Triple) : Exposed p q :=
  fin (result p q) p q rfl rfl rfl rfl rfl

end JsProof.Test262.RestSubclass
