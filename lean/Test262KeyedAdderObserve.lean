import Test262KeyedAdderConstruct

/-!
The projection keeps each actual receiver and each forwarded key and
value. A result pair is compared to a real dense input pair by reading
its length and both elements. Array and item identities stay distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedAdder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf Item Initial Source)
open KeyedConstructor (ErrorName)
open Keyed.Constructor (Context Origin End)
open ObjectBox (World)

def nth : List α → Nat → Option α
  | [],_ => none
  | a::_,0 => some a
  | _::tail,n+1 => nth tail n

def length (g : Logs) (x : String) : Option V := do
  guard (g.buffers.contains x)
  match x with
  | "results" => return num g.results.length
  | "added" => return num g.added.length
  | "_this" => return num g.receivers.length
  | _ => none

def field (r : Row) (name : String) : Option V := do
  guard (decide (r.monitor = .entries))
  match name with
  | "_this" => return .object r.receiver
  | "key" => return r.k
  | "value" => return r.v
  | _ => none

def atIndex (g : Logs) (x : String) (i : Nat) (prop : Option String) : Option V := do
  guard (g.buffers.contains x)
  match x,prop with
  | "results",some p => field (← nth g.results i) p
  | "added",none => nth g.added i
  | "_this",none => return .object (← nth g.receivers i)
  | _,_ => none

def left (s : State) : Check → Option V
  | .counter => return num (← s.logs.counter)
  | .length x => length s.logs x
  | .node x i prop => atIndex s.logs x i prop
  | .proto x => return (← KeyedTable.value s.env (.protoOf x)).1
  | .size x => do
    let c : KeyedTable.Call := ⟨.size,none,[]⟩
    return (← KeyedTable.normal s.env ⟨.leaf (.localVar x),[c]⟩).1

def same (s : State) (c : Check) (x : Leaf) : Option State := do
  let v ← left s c
  let (w,t) ← KeyedTable.value s.env x
  guard (decide (v = w))
  return {s with env := t}

def pair (s : State) (i j : Nat) : Option State := do
  let r ← nth s.logs.results i
  guard (decide (r.monitor = .pairs))
  let (arr,n) ← s.input
  guard (decide (j < n))
  let .object p ← ObjectBox.read s.env.heap arr (Assign.indexKey j) | none
  KeyedTable.verifyRead s.env.heap p Assign.lengthKey (num 2)
  KeyedTable.verifyRead s.env.heap p (Assign.indexKey 0) r.k
  KeyedTable.verifyRead s.env.heap p (Assign.indexKey 1) r.v
  return s

def list (s : State) (xs : List Leaf) : Option State := do
  guard (s.logs.buffers.contains "added")
  let (vs,t) ← KeyedTable.collect KeyedTable.value s.env xs
  guard (decide (s.logs.added = vs))
  return {s with env := t}

def Same (s : State) (c : Check) (x : Leaf) (z : State) :=
  ∃ v t, left s c = some v ∧ KeyedTable.value s.env x = some (v,t) ∧ z = {s with env := t}

def Pair (s : State) (i j : Nat) :=
  ∃ r arr n p, nth s.logs.results i = some r ∧ r.monitor = .pairs ∧
    s.input = some (arr,n) ∧ j < n ∧
    ClassBoxed.Data s.env.heap arr (Assign.indexKey j) (.object p) ∧
    ClassBoxed.Data s.env.heap p Assign.lengthKey (num 2) ∧
    ClassBoxed.Data s.env.heap p (Assign.indexKey 0) r.k ∧
    ClassBoxed.Data s.env.heap p (Assign.indexKey 1) r.v

def Compared (s : State) (xs : List Leaf) (z : State) :=
  s.logs.buffers.contains "added" = true ∧
    ∃ t, KeyedTable.Collected KeyedTable.value s.env xs s.logs.added t ∧ z = {s with env := t}

variable {s z : State} {c : Check} {x : Leaf} {i j : Nat} {xs : List Leaf}

theorem same_sound (ok : same s c x = some z) : Same s c x z := by
  obtain ⟨_,lhs,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,rhs,tail⟩ := unpack rest
  obtain ⟨_,eq,done⟩ := unpack tail
  cases done;cases of_decide_eq_true (guarded eq)
  exact ⟨_,_,lhs,rhs,rfl⟩

theorem pair_sound (ok : pair s i j = some z) : Pair s i j ∧ z = s := by
  obtain ⟨_,row,rest⟩ := unpack ok
  obtain ⟨_,shape,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,src,rest⟩ := unpack rest
  obtain ⟨_,bound,rest⟩ := unpack rest
  obtain ⟨val,read,tail⟩ := unpack rest
  cases val <;> try cases tail
  obtain ⟨⟨⟩,length,tail⟩ := unpack tail
  obtain ⟨⟨⟩,key,tail⟩ := unpack tail
  obtain ⟨⟨⟩,value,done⟩ := unpack tail
  cases done
  exact ⟨⟨_,_,_,_,row,of_decide_eq_true (guarded shape),src,of_decide_eq_true (guarded bound),
    ClassBoxed.data_iff.mp read,KeyedTable.verify_iff.mp length,KeyedTable.verify_iff.mp key,
    KeyedTable.verify_iff.mp value⟩,rfl⟩

theorem list_sound (ok : list s xs = some z) : Compared s xs z := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,values,tail⟩ := unpack rest
  obtain ⟨_,eq,done⟩ := unpack tail
  cases done;cases of_decide_eq_true (guarded eq)
  exact ⟨guarded seen,_,KeyedTable.collected_iff.mp values,rfl⟩
end JsProof.Test262.KeyedAdder
