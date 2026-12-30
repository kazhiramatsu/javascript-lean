import Test262SmStrictLengthRead

/-!
The parent is an array with its non-enumerable, non-configurable zero length. The child starts with no own properties. Its own length after the operation is writable, enumerable and configurable. The entire array node is compared across the child update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLength
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictReceiver (Store calls constructors)
open SmStrictPut (same assignment)
open Assign (lengthKey indexKey)


def arrayId := 4
def pushId := 5
def ctorId := 6

def parent : Object :=
  ((Arrays.build (some 0) 0 []).put (key "constructor") (.data (.object ctorId) true false true)).put
    (key "push") (.data (.object pushId) true false true)

def initial : Store :=
  let h := (FunctionNew.start.allocate parent).2
  let h := (h.allocate {prototype:=some 1}).2
  let h := (h.allocate (SmStrictReceiver.constructor arrayId false)).2
  (FunctionNew.ordinary h "test" 1).2

def factory : Arrays.Factory Unit := ⟨some arrayId,fun _ _ => ()⟩

def read (h : Store) (i : Nat) (k : Key) (want : V) : Option Unit := do
  let (.normal v,_) ← get calls h i k (.object i) h.nodes.length | none
  guard (decide (v = want))

def Reads (h : Store) (i : Nat) (k : Key) (v : V) :=
  Get calls h i k (.object i) h.nodes.length (.normal v,h)

theorem seen {h i k v} (ok : read h i k v = some ()) : Reads h i k v := by
  obtain ⟨⟨c,t⟩,hit,ok⟩ := unpack ok
  cases c with
  | normal x =>
    have eq : x = v := of_decide_eq_true (guarded ok)
    rw [eq] at hit
    obtain ⟨d,search,r⟩ := get_iff.mpr hit
    cases SmStrictReceiver.fixed r
    exact ⟨d,search,r⟩
  | _ => cases ok

def assign (m : Bool) (h : Store) (i : Nat) (k : String) (v : V) : Option Store := do
  let (.normal y,t) ← Assignment.run (assignment m (.object i) k v) h | none
  guard (decide (y = v))
  pure t

def Writes (m : Bool) (h : Store) (i : Nat) (k : String) (v : V) (t : Store) :=
  Assignment.Executes (assignment m (.object i) k v) h (.normal v,t)

theorem assigned {m h i k v t} (ok : assign m h i k v = some t) : Writes m h i k v t := by
  obtain ⟨⟨c,u⟩,hit,ok⟩ := unpack ok
  cases c with
  | normal x =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    rw [of_decide_eq_true (guarded eq)] at hit
    exact Assignment.run_iff.mp hit
  | _ => cases ok

def own (h : Store) (i : Nat) (k : Key) (v : Option Descriptor) : Option Unit := do
  let o ← h.node i
  guard (decide (o.own k = v))

def Own (h : Store) (i : Nat) (k : Key) (v : Option Descriptor) :=
  ∃ o, h.node i = some o ∧ o.own k = v

theorem descriptor {h i k v} (ok : own h i k v = some ()) : Own h i k v := by
  obtain ⟨o,hit,ok⟩ := unpack ok
  exact ⟨o,hit,of_decide_eq_true (guarded ok)⟩

def emptyChild (h : Store) (i p : Nat) : Option Unit := do
  let o ← h.node i
  guard (decide (o = Creation.blank (some p)))
  read h i lengthKey (num 0)

def Child (h : Store) (i p : Nat) :=
  h.node i = some (Creation.blank (some p)) ∧ Reads h i lengthKey (num 0)

theorem child {h i p} (ok : emptyChild h i p = some ()) : Child h i p := by
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  rw [of_decide_eq_true (guarded eq)] at node
  exact ⟨node,seen ok⟩

def report (before after : Store) (i p : Nat) (n : V) : Option Unit := do
  let parent ← before.node p
  guard (decide (after.node p = some parent))
  own after p lengthKey (some (Arrays.lengthDesc 0 true))
  own after i lengthKey (some (.fresh n))
  read after i lengthKey n

structure Image (before after : Store) (i p : Nat) (n : V) : Prop where
  preserved : ∃ a, before.node p = some a ∧ after.node p = some a
  parent : Own after p lengthKey (some (Arrays.lengthDesc 0 true))
  own : Own after i lengthKey (some (.fresh n))
  result : Reads after i lengthKey n

theorem reported {h t i p n} (ok : report h t i p n = some ()) : Image h t i p n := by
  obtain ⟨a,old,ok⟩ := unpack ok
  obtain ⟨_,yes,ok⟩ := unpack ok
  obtain ⟨_,parent,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  exact ⟨⟨a,old,of_decide_eq_true (guarded yes)⟩,descriptor parent,descriptor own,seen ok⟩

end JsProof.Test262.SmStrictLength
