import Test262SmClassMembersSyntax

/-!
ES2025 ClassDefinitionEvaluation, MethodDefinitionEvaluation and SetFunctionName. Allocate the class pair first. Every installed method carries its [[HomeObject]] and body, even a computed key that replaces the visible constructor property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

def start : Store :=
  let oop := (FunctionNew.root.put (key "hasOwnProperty") (.data (.object 11) true false true)).put
    (key "__proto__") (.accessor (some 12) (some 13) false true)
  let h := SmSuperSpread.initial.setNode 0 oop
  ⟨h.nodes ++ [
    {prototype:=some 0,properties:=[hidden "next" (.object 10) true]},
    fn 1 "" 0, fn 1 "next" 1, fn 1 "hasOwnProperty" 1,
    fn 1 "get __proto__" 0, fn 1 "set __proto__" 1],()⟩

def Entry.title (e : Entry) :=
  match e.kind with
  | .getter => "get " ++ e.name
  | .setter => "set " ++ e.name
  | .method | .generator => e.name

def Entry.home (e : Entry) (p : Nat) : Nat := if e.shared then p+1 else p

def Entry.function (e : Entry) (p : Nat) : Object :=
  if e.kind = .generator then fn 9 e.title 0 [link p true]
  else fn 1 e.title e.kind.arity

def Entry.prepare (e : Entry) (h : Store) : Store :=
  if e.kind = .generator then (h.allocate {prototype:=some 8}).2 else h

def Entry.allocate (e : Entry) (h : Store) :=
  (e.prepare h).allocate (e.function h.nodes.length)

theorem Entry.metadata (e : Entry) (p : Nat) :
    let f := e.function p
    f.own (key "name") = some (.data (str e.title) false false true) ∧
    f.own (key "length") = some (.data (num e.kind.arity) false false true) ∧
    f.own (key "prototype") = if e.kind = .generator then
      some (.data (.object p) true false false) else none := by
  rcases e with ⟨_,k,_,_⟩
  cases k <;> exact ⟨rfl,rfl,rfl⟩

theorem Entry.fresh (e : Entry) (h : Store) :
    let pair := e.allocate h
    (e.prepare h).node pair.1 = none ∧
    pair.2.node pair.1 = some (e.function h.nodes.length) ∧
    (e.kind = .generator → h.node h.nodes.length = none ∧
      pair.2.node h.nodes.length = some {prototype:=some 8}) := by
  refine ⟨Heap.allocate_fresh _ _,Heap.node_allocate _ _,?_⟩
  intro k
  refine ⟨Heap.allocate_fresh h {prototype:=some 8},?_⟩
  unfold allocate prepare
  rw [ite_eq_left k]
  exact Heap.allocate_preserves (Heap.node_allocate _ _) _

structure Closure where
  id : Nat
  home : Nat
  element : Entry

structure State where
  heap : Store
  closures : List Closure

def place (p : Nat) (s : State) (e : Entry) : Option State := do
  let a := e.allocate s.heap
  let (.normal _,u) ← Properties.applyOne .object a.2 (e.home p) (key e.name) (e.kind.request a.1) | none
  pure ⟨u,⟨a.1,e.home p,e⟩::s.closures⟩

def Placed (p : Nat) (s : State) (e : Entry) (t : State) :=
  let a := e.allocate s.heap
  (∃ v, Properties.Applies .object a.2 (e.home p) (key e.name) (e.kind.request a.1)
    (.normal v,t.heap)) ∧ t.closures = ⟨a.1,e.home p,e⟩::s.closures

theorem place_iff {p s e t} : place p s e = some t ↔ Placed p s e t := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,done,eq⟩ := unpack ok
    cases out <;> cases eq
    exact ⟨⟨_,Properties.applyOne_iff.mp done⟩,rfl⟩
  · rintro ⟨⟨_,written⟩,kept⟩
    refine repack (Properties.applyOne_iff.mpr written) ?_
    cases t
    cases kept
    rfl

def install (p : Nat) (s : State) : List Entry → Option State
  | [] => some s
  | x::xs => do install p (← place p s x) xs

inductive Installed (p : Nat) : State → List Entry → State → Prop
  | nil : Installed p s [] s
  | next : Placed p s e t → Installed p t es u → Installed p s (e::es) u

theorem install_iff {p s es t} : install p s es = some t ↔ Installed p s es t := by
  constructor
  · induction es generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons e es ih =>
      intro ok
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .next (place_iff.mp one) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next one _ ih => exact repack (place_iff.mpr one) ih

def beginClass (h : Store) (name : String) (d : Definition) : State :=
  ⟨TargetSuper.fresh TargetSuper.origin name d.arity h,[]⟩

def define (h : Store) (name : String) (d : Definition) :=
  install h.nodes.length (beginClass h name d) d.entries

def Defined (h : Store) (name : String) (d : Definition) (s : State) :=
  Installed h.nodes.length (beginClass h name d) d.entries s

theorem define_iff {h name d s} : define h name d = some s ↔ Defined h name d s := install_iff

theorem beginClass.links (h : Store) (name : String) (d : Definition) :
    let p := h.nodes.length
    let u := (beginClass h name d).heap
    u.node p = some (TargetSuper.proto (some 0) (p+1)) ∧
    u.node (p+1) = some (TargetSuper.constructor name d.arity 1 p) ∧
    ∀ i o, h.node i = some o → u.node i = some o :=
  (TargetSuper.materialized TargetSuper.origin name d.arity h).2.2

end JsProof.Test262.SmClassMembers
