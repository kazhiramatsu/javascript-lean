import Test262SmStrictGetRead
import ObjectPrototypeBoundarySet
import ObjectDefineProperty

/-!
GetPrototypeOf boxes this primitive, then the script installs an accessor from a descriptor object. OrdinarySetPrototypeOf stops the cycle check at the newly allocated exotic proxy without invoking a trap on its target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (Elements realm expr same)
open Assign (indexKey)

open Prototypes.Boundary (Changes changed update)
open SmStrictReceiver (ordinaryObj)
open Objects.Properties (defineProperty toDescriptor successful_definition)

def fn : Object := {prototype:=some 1}

def descriptor (g : Nat) : Object :=
  {prototype:=some 0,properties:=[(key "get",.fresh (.object g))]}

def props (g : Nat) : Objects.Properties.Hooks Unit := ⟨calls,fun _ i => i == g⟩

def first (u : Store) :=
  let (g,t) := u.allocate fn
  (g,t.allocate (descriptor g))

def define (u : Store) (p : Nat) : Option (Nat × Store) := do
  let (g,i,h) := first u
  let (.normal out,t) ← defineProperty .object (props g) h 3 (.object p) (key "getter")
    (.object i) | none
  guard (decide (out = .object p))
  pure (g,t)

def Defined (u : Store) (p g : Nat) (t : Store) :=
  let (i,h) := (first u).2
  g = u.nodes.length ∧ u.node g = none ∧
  ∃ (d : Objects.Properties.Fields) (v : Store) (a b : Object), Objects.Properties.toDescriptor (props g) h 3 (.object i) = some (Objects.Completion.normal d,v) ∧
    d.valid = true ∧ v.node p = some a ∧ Objects.Properties.Applied a (key "getter") d b ∧
    t.node p = some b ∧ t = v.setNode p b

theorem defined {u p g t} (ok : define u p = some (g,t)) :
    Defined u p g t := by
  obtain ⟨⟨r,v⟩,call,ok⟩ := unpack ok
  cases r with
  | normal x =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    have e : x = .object p := of_decide_eq_true (guarded eq)
    cases e
    exact ⟨rfl,u.allocate_fresh fn,successful_definition call⟩
  | _ => cases ok

def setup (x : V) (h : Store) : Option (Nat × Nat × Store) := do
  let (.normal (.object p),u) ← Lineage.objectGet realm h x | none
  pure (p,← define u p)

theorem started {x h p g t} (ok : setup x h = some (p,g,t)) :
    ∃ u, Lineage.objectGet realm h x = some (.normal (.object p),u) ∧ Defined u p g t := by
  obtain ⟨⟨r,u⟩,call,ok⟩ := unpack ok
  cases r with
  | normal v =>
    cases v with
    | object p =>
      obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
      cases ok
      exact ⟨u,call,defined made⟩
    | _ => cases ok
  | _ => cases ok

inductive Mode where | trap | relay
  deriving Repr,DecidableEq

structure Proxy where
  method : Nat
  target : Nat
  handler : Nat
  object : Nat

def target : Mode → Nat → Object
  | .trap,_ => ordinaryObj
  | .relay,g => {prototype:=some 0,properties:=[(key "getter2",.accessor (some g) none true true)]}

def handler : Mode → Nat → Object
  | .trap,g => descriptor g
  | .relay,_ => ordinaryObj

def spawn (m : Mode) (h : Store) : Proxy × Store :=
  let (g,a) := h.allocate fn
  let (v,b) := a.allocate (target m g)
  let (o,c) := b.allocate (handler m g)
  let (i,t) := c.allocate {}
  (⟨g,v,o,i⟩,t)

def Proxy.ordinary (q : Proxy) (i : Nat) := i != q.object

def attach (m : Mode) (h : Store) (p : Nat) : Option (Proxy × Store) := do
  let (q,t) := spawn m h
  let (.normal true,u) ← update q.ordinary t p (some q.object) | none
  pure (q,u)

def Attached (m : Mode) (h : Store) (p : Nat) (q : Proxy) (t : Store) :=
  ∃ u, spawn m h = (q,u) ∧ h.node q.method = none ∧
    Changes q.ordinary u p (some q.object) (.normal true,t)

theorem attached {m h p q t} (ok : attach m h p = some (q,t)) :
    Attached m h p q t := by
  obtain ⟨⟨r,u⟩,hit,ok⟩ := unpack ok
  cases r with
  | normal b =>
    cases b <;> cases ok
    exact ⟨_,rfl,h.allocate_fresh fn,changed hit⟩
  | _ => cases ok

end JsProof.Test262.SmStrictGet
