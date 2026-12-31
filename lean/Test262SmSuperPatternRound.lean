import Test262SmSuperPatternStep
import Test262HarnessArrayCompare

/-!
Finish a two-target destructuring operation in an arbitrary stable heap. No third next() is performed. IteratorClose still queries return, then compareArray reads both lengths and all four entries.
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

open SmSuperSpread (iterator)
open SmSuperDelete (project)

def initLog (h : Store) := (h.allocate empty).2
def acquired (h : Store) := ((initLog h).allocate iterator).2
def interim (h : Store) (x : V) := (added (acquired h) x).setNode h.nodes.length (one x)
def final (h : Store) (x y : V) := (added (interim h x) y).setNode h.nodes.length (two x y)
def done (p : Program) (h : Store) := final h (v p) (w p)
def closeHooks : Assignment.Closing.Hooks Unit := ⟨deny,fun _ _ => false⟩

structure Round (p : Program) (h : Store) (method : String) (id : Nat) : Prop where
  invoked : Finds h 21 method id 2
  prep : Finds h 21 "prepForTest" 17 2
  fresh : SmSuperSpread.Allocated h [] h.nodes.length (initLog h)
  symbol : Get deny (initLog h) 14 SmSuperSpread.symbol (.object 14) 2 (.normal (.object 5),initLog h)
  iterator : (acquired h).node (h.nodes.length+1) = some SmSuperSpread.iterator
  next : Finds (acquired h) (h.nodes.length+1) "next" 7 2
  first : Item p h.nodes.length 0 12 "minutes" (v p) empty (acquired h) (interim h (v p))
  second : Item p h.nodes.length 1 13 "intendent" (w p) (one (v p))
    (interim h (v p)) (done p h)
  live : (SmSuperIteration.Items.cursor (done p h) 2).cursor.source = some 14
  returnMethod : Get deny (done p h) (h.nodes.length+1) (key "return") (.object (h.nodes.length+1))
    (done p h).nodes.length (.normal .undef,done p h)
  close : Assignment.Closing.Closed closeHooks (done p h) (h.nodes.length+1)
    (.normal ()) (.normal (),done p h)
  check : Finds (done p h) 21 "testAsserts" 18 2
  compare : HarnessArray.Compared (project (done p h)) ⟨h.nodes.length,2⟩ ⟨14,2⟩ true
  nextCall : Stable p (done p h)
  log : (done p h).node h.nodes.length = some (two (v p) (w p))

variable {p : Program} {h : Store}

theorem compared {i} (src : h.node 14 = some (source p))
    (log : h.node i = some (two (v p) (w p))) :
    HarnessArray.Compared (project h) ⟨i,2⟩ ⟨14,2⟩ true := by
  have used (id : Nat) (o : Object) (k : Key) (val : V) (wr e c : Bool)
      (node : h.node id = some o) (hit : o.own k = some (.data val wr e c)) :
      Objects.get TryCatch.calls (project h) id k (.object id) h.nodes.length =
        some (.normal val,project h) :=
    get_iff.mp ⟨_,Search.mono (Search.own (n:=0) node hit)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)),.data⟩
  exact ⟨⟨(by decide : 2 ≤ Arrays.maxLength),used _ _ _ _ true false false src rfl⟩,
    ⟨(by decide : 2 ≤ Arrays.maxLength),used _ _ _ _ true false false log rfl⟩,.inl ⟨rfl,
    .next ⟨v p,used _ _ _ _ true true true src rfl,used _ _ _ _ true true true log rfl⟩
      (.next ⟨w p,used _ _ _ _ true true true src rfl,used _ _ _ _ true true true log rfl⟩ .done)⟩⟩

theorem Stable.finds (s : Stable p h) {name : String} {id : Nat}
    (free : (receiver 15).own (key name) = none)
    (hit : h4.own (key name) = some (ClassDefinition.method id)) :
    Finds h 21 name id 2 :=
  ⟨_,.parent s.recv free rfl (.own s.child hit),.data⟩

theorem closeMethod {i} (s : Stable p h) (obj : h.node i = some iterator) :
    Get deny h i (key "return") (.object i) h.nodes.length (.normal .undef,h) :=
  ⟨none,Search.mono (.parent obj rfl rfl (.parent s.iterator rfl rfl (.missing (n:=0) s.root rfl rfl)))
    (Nat.le_trans (by decide : 3 ≤ 22) (Heap.node_lt s.recv)),.absent⟩

theorem round (s : Stable p h) (m : Matched p) {id : Nat} {name : String}
    (free : (receiver 15).own (key name) = none)
    (hit : h4.own (key name) = some (ClassDefinition.method id)) :
    Round p h name id := by
  have late := Heap.node_lt s.recv
  have len : (initLog h).nodes.length = h.nodes.length+1 := by
    rw [initLog,Heap.allocate]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have it : (acquired h).node (h.nodes.length+1) = some iterator := by
    rw [← len];exact (initLog h).node_allocate _
  have emptySlot : (acquired h).node h.nodes.length = some empty :=
    Heap.allocate_preserves (h.node_allocate _) _
  have a : Stable p (acquired h) := (s.add _).add _
  have left := pushFirst (slot:=h.nodes.length) (h:=added (acquired h) (v p))
    ⟨Heap.allocate_preserves a.root _,Heap.allocate_preserves a.array _,
      Heap.allocate_preserves emptySlot _⟩ (v p)
  have b : Stable p (interim h (v p)) := (a.add _).outside late _
  have right := pushSecond (slot:=h.nodes.length) (x:=v p) (h:=added (interim h (v p)) (w p))
    ⟨Heap.allocate_preserves b.root _,Heap.allocate_preserves b.array _,
      Heap.allocate_preserves (Heap.node_setNode (Heap.allocate_preserves emptySlot _) _) _⟩ (w p)
  have c : Stable p (done p h) := (b.add _).outside late _
  have keep : h.nodes.length+1 ≠ h.nodes.length := Nat.succ_ne_self _
  have it2 : (interim h (v p)).node (h.nodes.length+1) = some iterator :=
    (Heap.node_setNode_other _ keep _).trans (Heap.allocate_preserves it _)
  have it3 : (done p h).node (h.nodes.length+1) = some iterator :=
    (Heap.node_setNode_other _ keep _).trans (Heap.allocate_preserves it2 _)
  have ret := closeMethod c it3
  have log : (done p h).node h.nodes.length = some (two (v p) (w p)) :=
    Heap.node_setNode right.before _
  exact ⟨s.finds free hit,s.finds rfl rfl,SmSuperSpread.array_iff.mp rfl,
    ⟨_,.parent (Heap.allocate_preserves s.source _) rfl rfl
      (.own (Heap.allocate_preserves s.array _) rfl),.data⟩,it,
    ⟨_,.parent it rfl rfl (.own a.iterator rfl),.data⟩,
    process (i:=0) (x:=v p) (field:="minutes") (f:=12) a (by decide) rfl rfl (congrArg some m.1) left,
    process (i:=1) (x:=w p) (field:="intendent") (f:=13) b (by decide) rfl rfl (congrArg some m.2) right,
    rfl,ret,⟨_,ret,rfl⟩,c.finds rfl rfl,compared c.source log,c,log⟩

end JsProof.Test262.SmSuperPattern
