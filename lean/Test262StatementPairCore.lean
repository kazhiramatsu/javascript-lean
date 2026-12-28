import Test262StatementPairForm

/-!
The generated statement-list fragment. Every allocation and lexical write is retained by the next item. Comma discards only its first value. An empty completion is represented separately from a present undefined value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

def Head.slot : Head → Option V
  | .labelled n => some (num n)
  | _ => none

def Head.run : Head → Frame → Option Frame
  | .cls => introduction
  | _ => some

def Last.elements (item : Option Nat) := item.toList.map num

def closureCode (block : Bool) (n : Nat) : ArrowBindings.Definition :=
  let term := ArrowBindings.Term.atom (.natural n)
  ⟨.empty,if block then .give term else .concise term⟩

/-- The empty capture list is a projection to free variables. Both
admitted arrow bodies are constants, and the created arrow is unnamed. -/
def allocate (block : Bool) (n : Nat) (s : Frame) : V × Frame :=
  let (c,h) := ArrowBindings.create s.heap (closureCode block n) "" []
  (.object c.pointer,{s with heap := h,closure := some c})

theorem callable (block n s) :
    let (v,t) := allocate block n s
    ∃ c : Closure, v = .object c.pointer ∧ t.closure = some c ∧ s.heap.node c.pointer = none ∧
      t.heap.node c.pointer = some ((closureCode block n).node "") ∧
      ∀ r args, c.invoke t.heap r args = some (num n,t.heap) := by
  refine ⟨(ArrowBindings.create s.heap (closureCode block n) "" []).1,rfl,rfl,
    s.heap.allocate_fresh ((closureCode block n).node ""),s.heap.node_allocate ((closureCode block n).node ""),?_⟩
  cases block <;> intro r args <;> rfl

def Last.run (place : Place) (s : Frame) : Last → Option (Option V × Frame)
  | .block => some (none,s)
  | .labelled n => some (some (num n),s)
  | .array item => do
    let (i,h) ← ArrowBindings.array s.heap (elements item)
    pure (some (.object i),{s with heap := h})
  | .arrow b n =>
    let (v,t) := allocate b n s
    some (some v,t)
  | .comma n m =>
    let (_,t) := allocate false n s
    some (some (num m),t)
  | .bindings n => do
    let t ← group s n
    let v ← t.env.read place.goal (key "b")
    pure (some v,t)

theorem binds {s n t} (ok : group s n = some t) (place : Place) :
    Last.run place s (.bindings n) = some (some (num n),t) :=
  repack ok (repack ((grouped ok).2.2 place.goal).2.1 rfl)

theorem only_empty {s t z place} (ok : Last.run place s z = some (none,t)) :
    z = .block ∧ t = s := by
  cases z with
  | block => cases ok; exact ⟨rfl,rfl⟩
  | labelled | arrow | comma => cases ok
  | bindings n =>
    obtain ⟨u,h,_⟩ := unpack (show (do
      let t ← group s n
      let v ← t.env.read place.goal (key "b")
      pure (some v,t)) = some (none,t) from ok)
    exact nomatch (Option.some.inj ((binds h place).symm.trans ok))
  | array item =>
    obtain ⟨⟨_,_⟩,_,h⟩ := unpack ok
    cases h

/-- A strict caller supplies strictness to eval. It does not insert
a directive into the string being evaluated. -/
def Place.seed : Place → Option V
  | .script true => some (str "use strict")
  | _ => none

def carry (left right : Option V) := right.orElse (fun _ => left)

def Place.prior (place : Place) (a : Head) := carry place.seed a.slot

def run (place : Place) (p : Program) (s : Frame) : Option (Option V × Frame) := do
  let entered ← prepare place p s
  let t ← p.first.run entered
  let (v,u) ← p.last.run place t
  pure (carry (place.prior p.first) v,u)

def observe (slot : Option V) := slot.getD .undef

structure Ran (place : Place) (p : Program) (s : Frame) (slot : Option V) (u : Frame) : Prop where
  trace : ∃ entered t v, prepare place p s = some entered ∧ p.first.run entered = some t ∧
    p.last.run place t = some (v,u) ∧ slot = carry (place.prior p.first) v

theorem run_iff {place p s v u} : run place p s = some (v,u) ↔ Ran place p s v u := by
  constructor
  · intro ok
    obtain ⟨e,h,ok⟩ := unpack ok
    obtain ⟨t,k,ok⟩ := unpack ok
    obtain ⟨⟨v,w⟩,l,ok⟩ := unpack ok
    cases ok
    exact ⟨e,t,v,h,k,l,rfl⟩
  · rintro ⟨e,t,v,h,k,l,rfl⟩
    exact repack h (repack k (repack l rfl))

theorem Ran.deterministic {place p s x y u t}
    (a : Ran place p s x u) (b : Ran place p s y t) : x = y ∧ u = t :=
  Prod.mk.inj (Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b)))

end JsProof.Test262.StatementPair
