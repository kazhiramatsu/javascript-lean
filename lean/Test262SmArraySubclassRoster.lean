import Test262SmArraySubclassClass

/-!
A live outer array contains distinct fresh Array instances. A non-indexed edit to the first instance leaves its prototype, array length and first hole unchanged.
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


def field := key "nonIndexedProp"

def inner (label : Option V) (i : Nat) :=
  match label,i with
  | some v,0 => (image 10 1).put field (.fresh v)
  | _,_ => image 10 1

theorem entries (label : Option V) (i : Nat) :
    (inner label i).prototype = some 10 ∧ Arrays.lengthOf (inner label i) = some (1,true) ∧
    (inner label i).own (indexKey 0) = none := by
  cases label <;> cases i <;> exact ⟨rfl,rfl,rfl⟩

structure Roster (c : String) (label : Option V) (h : Store) (o : Object) (n : Nat) : Prop where
  stable : Stable c h
  node : h.node 12 = some o
  dense : Dense o n
  bound : n ≤ Arrays.maxLength
  row (i : Nat) : i < n → h.node (idAt i) = some (inner label i)

variable {c : String} {label : Option V} {h t : Store} {o : Object} {n : Nat}

theorem Roster.allocated (ok : Roster c label h o n) (a : Object) :
    Roster c label (h.allocate a).2 o n :=
  ⟨ok.stable.allocated a,Heap.allocate_preserves ok.node _,ok.dense,ok.bound,
    fun i lt => Heap.allocate_preserves (ok.row i lt) _⟩

theorem Roster.readLength (ok : Roster c label h o n) :
    Get deny h 12 lengthKey (.object 12) 1 (.normal (num n),h) :=
  ⟨_,.own ok.node ok.dense.length,.data⟩

theorem Roster.atIndex (ok : Roster c label h o n) {i : Nat} (lt : i < n) :
    Get deny h 12 (indexKey i) (.object 12) 1 (.normal (.object (idAt i)),h) :=
  ⟨_,.own ok.node (ok.dense.item _ lt),.data⟩

theorem Roster.push (ok : Roster c label h o n) :
    Get deny h 12 (key "push") (.object 12) 2 (.normal (.object 9),h) :=
  ⟨_,.parent ok.node (ok.dense.methodAbsent ok.bound rfl (by decide)) ok.dense.proto
    (.own ok.stable.arrays rfl),.data⟩

theorem Roster.iterator (ok : Roster c label h o n) :
    Get deny h 12 SmSuperSpread.symbol (.object 12) 2 (.normal (.object 5),h) :=
  ⟨_,.parent ok.node (ok.dense.methodAbsent ok.bound rfl (by decide)) ok.dense.proto
    (.own ok.stable.arrays rfl),.data⟩

theorem Roster.compare (ok : Roster c label h o n) {i : Nat} (lt : i < n)
    (r : Boxing.Realm Unit) :
    Lineage.objectGet r h (.object (idAt i)) = some (.normal (.object 10),h) ∧
    Get deny h 11 (key "prototype") (.object 11) 1 (.normal (.object 10),h) ∧
    Properties.same (.object 10) (.object 10) = true := by
  refine ⟨?_,ok.stable.read,rfl⟩
  rw [Lineage.object_agrees]
  exact Lineage.direct_iff.mpr ⟨_,ok.row i lt,by rw [(entries label i).1];rfl⟩

structure Live (c : String) (label : Option V) (h : Store) (n : Nat) : Prop where
  roster : ∃ o, Roster c label h o n
  size : h.nodes.length = idAt n

theorem begin (c : String) : Live c none (initial c) 0 :=
  ⟨⟨_,(created c).2.2.2.1,rfl,empty,by decide,(fun _ lt => nomatch lt)⟩,rfl⟩

end JsProof.Test262.SmArraySubclass
