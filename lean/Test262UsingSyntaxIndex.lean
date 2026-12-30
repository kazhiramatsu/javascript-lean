import Test262UsingSyntaxAwait
import ObjectArrayWrite

/-!
The indexed branch resolves the globals first, stringifies +0 and requires that no prototype supplied a slot. An assignment writes a fresh descriptor and extends length. Await of the missing property observes undefined and keeps the array empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSyntax
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


def globals : List ResourceEffect.Op :=
  [.variableDef "using" .array,.variableDef "x" (.init (.literal (num 0)))]

def enter (a : Bool) (h : World) : World :=
  if a then (ResourcePromise.fresh 11 h).2 else h

def zero := Assign.indexKey 0
def insert (o : Object) := Arrays.writeElement o 0 true zero (.primitive .null)

def action (a : Bool) (h : World) (i : ObjectId) (o : Object) : Option Queue := do
  if a then
    guard (ResourceStack.load .sync h i "0" = some .undef)
    let q ← checkpoint true h
    return ← release true q q.world
  else
    guard (insert o).1
    return {world:=h.setNode i (insert o).2}

def Action (a : Bool) (h : World) (i : ObjectId) (o : Object) (out : Queue) : Prop :=
  if a then
    ResourceStack.Reads .sync h i "0" .undef ∧
    ∃ q, Resumed true h q ∧ Released true q q.world out
  else
    ∃ next, insert o = (true,next) ∧ next.own zero = some (.fresh (.primitive .null)) ∧
      Arrays.lengthOf next = some (1,true) ∧ out.world = h.setNode i next ∧
      out.world.node i = some next

theorem acted {a} {h : World} {i : ObjectId} {o : Object} {out} (node : h.node i = some o) (fresh : o.own zero = none)
    (ext : o.extensible = true) (small : Arrays.lengthOf o = some (0,true))
    (ok : action a h i o = some out) : Action a h i o out := by
  cases a with
  | true =>
    obtain ⟨_,read,rest⟩ := unpack ok
    obtain ⟨q,suspended,last⟩ := unpack rest
    exact ⟨ResourceStack.load_iff.mp (gate.mp read),q,resumed suspended,released last⟩
  | false =>
    obtain ⟨_,written,last⟩ := unpack ok
    cases last
    have stored : insert o = (true,(insert o).2) := Prod.ext (guarded written) rfl
    have slot := Arrays.write_readback stored
    rw [Object.replacement,fresh,ext] at slot
    have index : zero.arrayIndex = some 0 := by rfl
    have size := Arrays.write_length (Arrays.index_ne_length index) small stored
    exact ⟨_,stored,slot,size,rfl,Heap.node_setNode node _⟩

def index (a : Bool) : Option Queue := do
  let f ← UsingOrder.begin false globals
  let h := enter a f.heap
  let i ← ResourceEffect.ref f.env h "using"
  guard (ResourceEffect.lookup f.env h "x" = some (num 0))
  let o ← h.node i
  guard (Objects.search h i zero h.nodes.length = some none)
  guard (o.own zero = none)
  guard o.extensible
  guard (Arrays.lengthOf o = some (0,true))
  action a h i o

def Indexed (a : Bool) (out : Queue) : Prop :=
  ∃ f i o, UsingOrder.Created false globals f ∧
    let h := enter a f.heap
    ResourceEffect.ref f.env h "using" = some i ∧
    ResourceStack.Reads f.env.family h f.env.scope "x" (num 0) ∧ zero = key "0" ∧
    h.node i = some o ∧ Objects.Search h i zero h.nodes.length none ∧
    Arrays.lengthOf o = some (0,true) ∧ Action a h i o out

theorem indexed {a out} (ok : index a = some out) : Indexed a out := by
  obtain ⟨f,init,rest⟩ := unpack ok
  obtain ⟨i,array,rest⟩ := unpack rest
  obtain ⟨_,arg,rest⟩ := unpack rest
  obtain ⟨o,node,rest⟩ := unpack rest
  obtain ⟨_,look,rest⟩ := unpack rest
  obtain ⟨_,fresh,rest⟩ := unpack rest
  obtain ⟨_,ext,rest⟩ := unpack rest
  obtain ⟨_,small,last⟩ := unpack rest
  exact ⟨f,i,o,UsingOrder.created init,array,(ResourceEffect.looked_up (gate.mp arg)).2,
    rfl,node,Objects.search_iff.mpr (gate.mp look),gate.mp small,
    acted node (gate.mp fresh) (guarded ext) (gate.mp small) last⟩

end JsProof.Test262.UsingSyntax
