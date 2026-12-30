import Test262SmArraySubclassRoster

/-!
Read the push method before evaluating new C(1). Perform the slot write with no inherited setter, then the explicit length write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


theorem absent_index {i : Nat} (small : i < Arrays.maxLength) :
    FunctionNew.root.own (indexKey i) = none ∧
      SmArrayTarget.arrayPrototype.own (indexKey i) = none := by
  have ctor : indexKey i ≠ key "constructor" := Ne.symm (nonindex rfl small)
  have push : indexKey i ≠ key "push" := Ne.symm (nonindex rfl small)
  have iter : indexKey i ≠ SmSuperSpread.symbol := Ne.symm (nonindex rfl small)
  have vals : indexKey i ≠ key "values" := Ne.symm (nonindex rfl small)
  constructor
  · change (if indexKey i = key "constructor" then some (.data (.object 2) true false true) else none)
      = (none : Option Descriptor)
    rw [ite_eq_right ctor]
  · rw [SmArrayTarget.arrayPrototype,Object.own_put_other _ (Arrays.indexKey_not_length small),
        Object.own_put_other _ push,Object.own_put_other _ ctor]
    change (if indexKey i = SmSuperSpread.symbol then some (.data (.object 5) true false true)
      else if indexKey i = key "values" then some (.data (.object 5) true false true)
      else none) = (none : Option Descriptor)
    rw [ite_eq_right iter,ite_eq_right vals]

variable {c : String} {label : Option V} {h : Store} {n : Nat} {o : Object}

theorem Roster.unoccupied (ok : Roster c label h o n) (room : n < Arrays.maxLength) :
    Search h 12 (indexKey n) 3 none := by
  obtain ⟨base,proto⟩ := absent_index room
  exact .parent ok.node (ok.dense.free room) ok.dense.proto
    (.parent ok.stable.arrays proto rfl (.missing ok.stable.root base rfl))

def commit (h : Store) (o : Object) (n : Nat) := (grow h).setNode 12 (appended o n)

structure Pushed (h : Store) (o : Object) (n : Nat) : Prop where
  method : Get deny h 12 (key "push") (.object 12) 2 (.normal (.object 9),h)
  argument : Made h
  fresh : h.nodes.length = idAt n
  receiver : (grow h).node 12 = some o
  length : Get deny (grow h) 12 lengthKey (.object 12) 1 (.normal (num n),grow h)
  integer : ArraySearch.toLength (ArraySearch.truncate (.ofNat n)) = n
  allowed : n+1 ≤ ArraySearch.limit
  free : Search (grow h) 12 (indexKey n) 3 none
  write : Arrays.writeElement o n true (indexKey n) (.object (idAt n)) = (true,extended o n)
  grown : Arrays.lengthOf (extended o n) = some (n+1,true)
  final : Arrays.resize (extended o n) (n+1) (n+1) = (true,appended o n)
  saved : (commit h o n).node 12 = some (appended o n)
  outcome : Get deny (commit h o n) 12 lengthKey (.object 12) 1 (.normal (num (n+1)),commit h o n)

theorem id_late (i : Nat) : 12 < idAt i := Nat.le_add_right 13 i

theorem Roster.pushed (ok : Roster c label h o n) (id : h.nodes.length = idAt n)
    (room : n < Arrays.maxLength) : Pushed h o n := by
  have after := ok.allocated (image 10 1)
  have larger := ok.dense.append room
  have saved := Heap.node_setNode after.node (appended o n)
  exact ⟨ok.push,ok.stable.make,id,after.node,after.readLength,exact_size ok.bound,
    Nat.le_trans room (by decide),after.unoccupied room,indexed_write ok.dense room,
    Arrays.length_read _ _ room,explicit_length _ _,saved,⟨_,.own saved larger.length,.data⟩⟩

theorem Roster.advance (ok : Roster c label h o n) (id : h.nodes.length = idAt n)
    (room : n < Arrays.maxLength) (ready : label = none ∨ 0 < n) :
    Roster c label (commit h o n) (appended o n) (n+1) := by
  have after := ok.allocated (image 10 1)
  refine ⟨after.stable.changed (Nat.le_refl 12) _,Heap.node_setNode after.node _,
    ok.dense.append room,room,?_⟩
  intro i lt
  rw [commit,Heap.node_setNode_other _ (Ne.symm (Nat.ne_of_lt (id_late i)))]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | prev
  · cases eq
    rw [← id]
    have fresh : inner label n = image 10 1 := by
      -- The only labelled row comes from a previous mutation. At the
      -- creation of row zero the roster must therefore be unlabelled.
      rcases ready with rfl | pos
      · rfl
      · cases n with
        | zero => cases pos
        | succ => cases label <;> rfl
    rw [fresh]
    exact h.node_allocate _
  · exact after.row i prev

theorem pushed_size (h : Store) (o : Object) (n : Nat) (id : h.nodes.length = idAt n) :
    (commit h o n).nodes.length = idAt (n+1) := by
  unfold commit grow Heap.setNode Heap.allocate
  dsimp only
  rw [List.length_set,List.length_append,id]
  rfl

end JsProof.Test262.SmArraySubclass
