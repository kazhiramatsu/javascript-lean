import Test262ErmLocalRead

/-!
Dynamic receivers retain real resources. Move transfers the two actual callback identities and receivers newest first, closes the prior stack and preserves the promise world. The getter client invokes the inherited disposed accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

def moveNames := ["stack","firstDisposable","secondDisposable","newStack"]

def setupMove (a b : Resource) : List ResourceEffect.Op :=
  [stack .async,a.bind .async "firstDisposable",b.bind .async "secondDisposable",
    useName "firstDisposable",useName "secondDisposable"]

def entry (f : Frame) (name : String) : Option Resources.Entry := do
  let i ← ResourceEffect.ref f.env f.heap name
  let (.normal (.object fn),_) ← Objects.get (ResourceStack.calls .async) f.heap i
    (.symbol 1) (.object i) f.heap.nodes.length | none
  some (.use fn i)

def transfer (a b : Resource) (h : World) : Option World := do
  let f ← runLocal .async moveNames (setupMove a b) h
  let i ← ResourceEffect.resolve f "stack" "move"
  let _node ← f.heap.node i
  let x ← entry f "firstDisposable"
  let y ← entry f "secondDisposable"
  guard (f.heap.extra.stacks i = some (.async,.pending [y,x]))
  let (.ok j,t) := Resources.move .async 4 (.object i) f.heap | none
  guard (i ≠ j)
  some t

structure Transferred (a b : Resource) (h t : World) : Prop where
  trace : ∃ start f i j x y,
    frame .async moveNames h = some start ∧ ResourceEffect.Trace (setupMove a b) start f ∧
    ResourceEffect.resolve f "stack" "move" = some i ∧
    entry f "firstDisposable" = some x ∧ entry f "secondDisposable" = some y ∧
    f.heap.extra.stacks i = some (.async,.pending [y,x]) ∧
    Resources.move .async 4 (.object i) f.heap = (.ok j,t) ∧
    i ≠ j ∧ f.heap.node j = none ∧ t.node j = some {prototype := some 4} ∧
    t.extra.stacks i = some (.async,.disposed) ∧
    t.extra.stacks j = some (.async,.pending [y,x]) ∧
    t.extra.store = f.heap.extra.store

theorem transferred {a b h t} (ok : transfer a b h = some t) : Transferred a b h t := by
  obtain ⟨f,run,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,member,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,left,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,right,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,slot,ok⟩ := Assign.bind_some_iff.mp ok
  have active := ResourceStack.gate.mp slot
  obtain ⟨j,u,moved,diff,fresh,proto,_,closed,same,store⟩ := Resources.moved node active 4
  rw [moved] at ok
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  obtain ⟨start,init,trace⟩ := local_trace run
  exact ⟨start,f,i,j,x,y,init,trace,member,left,right,active,moved,diff,fresh,proto,closed,same,store⟩

def getterOps (g : Getter) : List ResourceEffect.Op :=
  [stack .sync,g.resource.bind .sync "disposable",useName "disposable"] ++
    (if g.close then [.close "stack" false] else [])

def checkFlag (g : Getter) (h : World) : Option World := do
  let f ← runLocal .sync ["stack","disposable"] (getterOps g) h
  let i ← ResourceEffect.ref f.env f.heap "stack"
  guard (ResourceStack.load .sync f.heap i "disposed" = some (flag g.expected))
  some f.heap

def Observed (g : Getter) (h t : World) :=
  ∃ start f i,
    frame .sync ["stack","disposable"] h = some start ∧
    ResourceEffect.Trace (getterOps g) start f ∧ ResourceEffect.ref f.env f.heap "stack" = some i ∧
    t = f.heap ∧ ResourceStack.Reads .sync t i "disposed" (flag g.expected)

theorem observed {g h t} (ok : checkFlag g h = some t) : Observed g h t := by
  obtain ⟨f,run,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,found,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,eq⟩ := Assign.bind_some_iff.mp last
  cases eq
  obtain ⟨start,init,trace⟩ := local_trace run
  exact ⟨start,f,i,init,trace,found,rfl,ResourceStack.load_iff.mp (ResourceStack.gate.mp read)⟩

end JsProof.Test262.ErmLocal
