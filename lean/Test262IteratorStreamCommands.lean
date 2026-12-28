import Test262IteratorStreamAssertions

/-!
Bindings are mutable only when declared with let. The two result
properties are read in the order of the pattern. A restricted block
discards the new pair of lexical bindings and preserves all effects of
the initializer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

open IteratorTrace (reserve setLocal)

def assign (s : State) (b : Binding) (x : String) (e : Expr) : Option State := do
  let writable ← reserve s.heap b x
  let (v,t) ← normal s e
  return {t with heap := setLocal t.heap x writable v}

def Assigned (s z : State) (b : Binding) (x : String) (e : Expr) :=
  ∃ w v, ∃ t : State, reserve s.heap b x = some w ∧ Evaluated s e (t.env,.normal v,t.heap) ∧
    z = {t with heap := setLocal t.heap x w v}

theorem assign_iff {s b x e z} : assign s b x e = some z ↔ Assigned s z b x e := by
  constructor
  · intro ok
    obtain ⟨w,guardedName,rest⟩ := unpack ok
    obtain ⟨⟨v,t⟩,got,eq⟩ := unpack rest
    cases eq
    exact ⟨w,v,t,guardedName,normal_iff.mp got,rfl⟩
  · rintro ⟨_,_,t,reserved,ran,rfl⟩
    exact repack reserved (repack (normal_iff.mpr ran) rfl)

def keys (doneFirst : Bool) : String × String :=
  if doneFirst then ("done","value") else ("value","done")

def unpackResult (s : State) (how : Destructure) (doneFirst : Bool) (e : Expr) :
    Option (State × State) := do
  let b : Binding := match how with
    | .bind => .mutable
    | .update => .update
  let (x,y) := keys doneFirst
  let .true ← reserve s.heap b x | none
  let .true ← reserve s.heap b y | none
  let (.object id,t) ← normal s e | none
  let u ← staticRead t.heap id (key x)
  let h := setLocal t.heap x true u
  let v ← staticRead h id (key y)
  return (t,{t with heap := setLocal h y true v})

theorem unpacked {s how first e t z} (ok : unpackResult s how first e = some (t,z)) :
    let (x,y) := keys first
    ∃ id u v, Evaluated s e (t.env,.normal (.object id),t.heap) ∧
      Get (call t.env) t.heap id (key x) (.object id) t.heap.nodes.length (.normal u,t.heap) ∧
      (let h := setLocal t.heap x true u
       Get (call t.env) h id (key y) (.object id) h.nodes.length (.normal v,h) ∧
       z = {t with heap := setLocal h y true v}) := by
  unfold unpackResult at ok
  dsimp only at ok ⊢
  obtain ⟨a,_,rest⟩ := unpack ok
  cases a with
  | false => cases rest
  | true =>
    obtain ⟨b,_,rest⟩ := unpack rest
    cases b with
    | false => cases rest
    | true =>
      obtain ⟨⟨w,t'⟩,ran,rest⟩ := unpack rest
      cases w with
      | object i =>
        obtain ⟨u,one,rest⟩ := unpack rest
        obtain ⟨v,two,eq⟩ := unpack rest
        cases eq
        exact ⟨_,_,_,normal_iff.mp ran,IteratorPlan.static_get one _,IteratorPlan.static_get two _,rfl⟩
      | _ => cases rest

def block (s : State) (doneFirst : Bool) (e : Expr) (xs : List (String × Leaf)) :
    Option State := do
  let (t,localScope) ← unpackResult s .bind doneFirst e
  guard (verify localScope.heap [] xs)
  return t

theorem scope_checked {s first e xs t} (ok : block s first e xs = some t) :
    ∃ localScope, unpackResult s .bind first e = some (t,localScope) ∧
      ∀ x v, (x,v) ∈ xs → ∃ d, lookup localScope.heap [] x = some d ∧
        value localScope.heap [] v = some d := by
  obtain ⟨⟨_,l⟩,hit,rest⟩ := unpack ok
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  exact ⟨l,hit,fun _ _ found => verified (guarded yes) found⟩

def checkScope (s : State) (init : Option (String × Number)) (first : Bool)
    (e : Expr) (tests : List (String × Leaf)) : Option State := do
  let some (x,n) := init | block s first e tests
  let u ← assign s .mutable x ⟨.generator,[.invoke .drop (.limit n)]⟩
  let t ← block u first e tests
  return {t with heap := save t.heap {(data t.heap) with locals := (data s.heap).locals}}

theorem scope_restores {s x n first e tests z}
    (ran : checkScope s (some (x,n)) first e tests = some z) :
    (data z.heap).locals = (data s.heap).locals ∧
    ∃ u t, Assigned s u .mutable x ⟨.generator,[.invoke .drop (.limit n)]⟩ ∧
      block u first e tests = some t ∧ (data z.heap).sequences = (data t.heap).sequences := by
  obtain ⟨u,created,rest⟩ := unpack ran
  obtain ⟨t,checked,eq⟩ := unpack rest
  cases eq
  exact ⟨rfl,u,t,assign_iff.mp created,checked,rfl⟩

def drain (s : State) (x : String) (e : Expr) : Option State := do
  guard (((data s.heap).locals.lookup x).isNone)
  let (.object i,t) ← normal s e | none
  return {t with heap := ← drained t.env t.heap i}

def setup (s : State) : Cmd → Option State
  | .define code => do
    guard s.env.generator.isNone
    return {s with env := {s.env with generator := some code}}
  | .unpackResult how first e => (unpackResult s how first e).map Prod.snd
  | .block init first e tests => checkScope s init first e tests
  | .drain x e => drain s x e
  | _ => none

def run (s : State) : Cmd → Option State
  | .assign how x e => assign s how x e
  | .same a v => same s a v
  | .observe e b => observe s e b
  | .compare flag e xs => compare s flag e xs
  | cmd => setup s cmd

def Step (s z : State) : Cmd → Prop
  | .assign how x e => Assigned s z how x e
  | .same a v => Same s z a v
  | .observe e b => Observed s z e b
  | .compare flag e xs => Compared s z flag e xs
  | cmd => setup s cmd = some z

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd <;> first | exact assign_iff | exact observe_iff | exact same_iff | exact compare_iff | rfl
end JsProof.Test262.IteratorStream
