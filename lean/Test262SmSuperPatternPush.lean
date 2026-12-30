import Test262SmSuperPatternRealm

/-!
Two dense one-element push calls. Check the actual push method lookup, the missing index along the entire chain, the array-exotic write and the final explicit length write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

open SmSuperDelete (install installed Installed)

open Assign (indexKey lengthKey)
def empty := (Arrays.literal (some 4) []).getD {}

def append (o : Object) (i : Nat) (x : V) :=
  Arrays.withLength (o.put (indexKey i) (.fresh x)) (i+1) true
def one (x : V) := append empty 0 x
def two (x y : V) := append (one x) 1 y

-- Only an ordinary, growing, dense array. A getter or a pre-existing
-- numeric slot is outside the fragment, even if writable.
def push (h : Store) (slot : Nat) (x : V) : Option Store := do
  let (.normal (.object 9),_) ← Objects.get deny h slot (key "push") (.object slot) 2 | none
  let o ← h.node slot
  let (n,true) ← Arrays.lengthOf o | none
  guard (n < Arrays.maxLength)
  let .none ← Objects.search h slot (indexKey n) 3 | none
  let (true,next) := Arrays.writeElement o n true (indexKey n) x | none
  let (true,out) := Arrays.resize next (n+1) (n+1) | none
  pure (h.setNode slot out)

structure Pushed (h : Store) (slot i : Nat) (x : V) (o : Object) (t : Store) : Prop where
  method : Finds h slot "push" 9 2
  before : h.node slot = some o
  length : Arrays.lengthOf o = some (i,true)
  bound : i < Arrays.maxLength
  free : Search h slot (indexKey i) 3 none
  write : Arrays.writeElement o i true (indexKey i) x = (true,append o i x)
  lengthWrite : Arrays.resize (append o i x) (i+1) (i+1) = (true,append o i x)
  changed : t = h.setNode slot (append o i x)
  value : Get deny t slot (indexKey i) (.object slot) 1 (.normal x,t)
  next : Get deny t slot lengthKey (.object slot) 1 (.normal (num (i+1)),t)

theorem Pushed.run {h slot i x o t} (e : Pushed h slot i x o t) :
    push h slot x = some t := by
  unfold push
  refine repack (get_iff.mp e.method) ?_
  refine repack e.before ?_
  refine repack e.length ?_
  refine repack (SmSuperDelete.held e.bound) ?_
  refine repack (search_iff.mp e.free) ?_
  dsimp only
  rw [e.write]
  dsimp only
  rw [e.lengthWrite]
  exact congrArg some e.changed.symm

structure Live (h : Store) (slot : Nat) (o : Object) : Prop where
  root : h.node 0 = some FunctionNew.root
  array : h.node 4 = some SmArrayTarget.arrayPrototype
  log : h.node slot = some o

theorem pushFirst {h slot} (e : Live h slot empty) (x : V) :
    Pushed h slot 0 x empty (h.setNode slot (one x)) := by
  have after := Heap.node_setNode e.log (one x)
  exact ⟨⟨_,.parent e.log rfl rfl (.own e.array rfl),.data⟩,e.log,rfl,by decide,
    .parent e.log rfl rfl (.parent e.array rfl rfl (.missing e.root rfl rfl)),
    rfl,rfl,rfl,⟨_,.own after rfl,.data⟩,⟨_,.own after rfl,.data⟩⟩

theorem pushSecond {h slot x} (e : Live h slot (one x)) (y : V) :
    Pushed h slot 1 y (one x) (h.setNode slot (two x y)) := by
  have after := Heap.node_setNode e.log (two x y)
  exact ⟨⟨_,.parent e.log rfl rfl (.own e.array rfl),.data⟩,e.log,rfl,by decide,
    .parent e.log rfl rfl (.parent e.array rfl rfl (.missing e.root rfl rfl)),
    rfl,rfl,rfl,⟨_,.own after rfl,.data⟩,⟨_,.own after rfl,.data⟩⟩

end JsProof.Test262.SmSuperPattern
