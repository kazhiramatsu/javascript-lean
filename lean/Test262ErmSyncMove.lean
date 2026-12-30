import Test262ErmSyncAbsent
import Test262ErmLocalState

/-!
The first closed move rejects. Each open move allocates a distinct ordinary stack and transfers both actual entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSync
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

def pending (h : World) : Option World := do
  guard (load .sync h 2 "ReferenceError" = some (.object 21))
  let f ← runLocal .sync ["stack","newStack"] [stack .sync,.close "stack" false] h
  let i ← resolve f "stack" "move"
  guard (f.heap.extra.stacks i = some (.sync,.disposed))
  pure f.heap

theorem refused {h t} (ok : pending h = some t) :
    Reads .sync h 2 "ReferenceError" (.object 21) ∧
    ∃ f i, runLocal .sync ["stack","newStack"] [stack .sync,.close "stack" false] h = some f ∧
      resolve f "stack" "move" = some i ∧ f.heap = t ∧
      Resources.move .sync 4 (.object i) t = (.error .referenceError,t) := by
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,setup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,stop,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  refine ⟨load_iff.mp (gate.mp ctor),f,i,setup,call,rfl,?_⟩
  unfold Resources.move
  rw [(Resources.closed (gate.mp stop)).2.1]

def item (logged : Bool) (name : String) (m : Method) : ResourceEffect.Op :=
  let r : ResourceEffect.Literal := if logged then ErmFlow.literal .sync m
    else ErmLocal.Resource.literal ⟨m.value,m.pushed⟩ .sync
  .variableDef name (.init (.fresh r))

def names := "disposed" :: ErmLocal.moveNames

def setup (logged : Bool) (p : Pair) :=
  (if logged then [log] else []) ++
    [stack .sync,item logged "firstDisposable" p.x,item logged "secondDisposable" p.y,
      useName "firstDisposable",useName "secondDisposable"]

def entry (f : Frame) (name : String) : Option Resources.Entry := do
  let i ← ResourceEffect.ref f.env f.heap name
  let (.normal (.object fn),_) ← Objects.get (ResourceStack.calls .sync) f.heap i
    (.symbol 0) (.object i) f.heap.nodes.length | none
  pure (.use fn i)

def transfer (logged : Bool) (p : Pair) (h : World) : Option Frame := do
  let f ← runLocal .sync names (setup logged p) h
  let i ← resolve f "stack" "move"
  let _ ← f.heap.node i
  let x ← entry f "firstDisposable"
  let y ← entry f "secondDisposable"
  guard (f.heap.extra.stacks i = some (.sync,.pending [y,x]))
  let (.ok j,u) := Resources.move .sync 4 (.object i) f.heap | none
  let t ← ResourceEffect.assign {f with heap := u} "newStack" (.object j)
  guard (ResourceEffect.ref t.env t.heap "stack" = some i)
  guard (ResourceEffect.ref t.env t.heap "newStack" = some j)
  guard (i ≠ j)
  pure t

def Transferred (logged : Bool) (p : Pair) (h : World) (t : Frame) : Prop :=
  ∃ start f i j x y u,
    ErmLocal.frame .sync names h = some start ∧
    ResourceEffect.Trace (setup logged p) start f ∧
    resolve f "stack" "move" = some i ∧
    entry f "firstDisposable" = some x ∧ entry f "secondDisposable" = some y ∧
    f.heap.extra.stacks i = some (.sync,.pending [y,x]) ∧
    Resources.move .sync 4 (.object i) f.heap = (.ok j,u) ∧
    i ≠ j ∧ f.heap.node j = none ∧ u.node j = some {prototype := some 4} ∧
    u.extra.stacks i = some (.sync,.disposed) ∧
    u.extra.stacks j = some (.sync,.pending [y,x]) ∧
    ResourceEffect.assign {f with heap := u} "newStack" (.object j) = some t ∧
    ResourceEffect.ref t.env t.heap "stack" = some i ∧ ResourceEffect.ref t.env t.heap "newStack" = some j

theorem transferred {logged p h t} (ok : transfer logged p h = some t) :
    Transferred logged p h t := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,member,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨x,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨y,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,slot,rest⟩ := Assign.bind_some_iff.mp rest
  have active := gate.mp slot
  obtain ⟨j,u,moved,diff,fresh,proto,_,closed,open_,_⟩ := Resources.moved node active 4
  rw [moved] at rest
  obtain ⟨z,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,src,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,dest,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨start,decls,trace⟩ := local_trace init
  exact ⟨start,f,i,j,x,y,u,decls,trace,member,first,second,active,moved,diff,fresh,
    proto,closed,open_,write,gate.mp src,gate.mp dest⟩

end JsProof.Test262.ErmSync
