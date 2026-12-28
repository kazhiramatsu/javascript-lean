import Test262LiteralMethod
import ObjectSuperStore
import ObjectTag
import Test262NumberText

/-!
Allocate parent and child methods before changing the parent link. The new prototype is stored on the home object while closure identity, strictness, and every other object are preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Kind Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
abbrev V := Objects.Value

inductive Base where
  | constant (v : V)
  | prefix (s : Text)
  | getter (s : Text)
  | setter
  deriving Repr

inductive Operation where
  | value | getter | setter | method
  deriving Repr, DecidableEq, Lean.ToExpr

structure Target where
  op : Operation
  parameter : Bool := false
  yields : Bool := false
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | base (action : Base)
  | inheritFrom (entry : Target)
  deriving Repr

inductive Event where
  | evaluated (home : ObjectId) (receiver : V)
  | called (methodId : ObjectId) (receiver : V) (args : List V)
  | suspended (iterator : ObjectId)
  | request (iterator : ObjectId)
  | result (id : ObjectId) (done : Bool)
  deriving Repr, DecidableEq

structure Memory where
  methods : Registry Body := []
  trace : List Event := []
  valid : Bool := true

abbrev Store := Heap Memory

def builtin : ObjectId := LiteralMethod.baseNodes.length

def initial : Store :=
  let h : Store := {nodes := LiteralMethod.baseNodes,extra := {}}
  let (i,t) := h.allocate (fn GeneratorMeta.functionProto "toString" 0)
  t.setNode GeneratorMeta.objectProto
    {properties := [GeneratorMeta.hidden "toString" (.object i) true]}

def log (h : Store) (event : Event) : Store :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [event]}}

def install (h : Store) (name : String) (c : Closure Body) : Option (ObjectId × Store) := do
  let (f,t) ← LiteralMethod.install h (ascii name) c
  let id ← LiteralMethod.refer t c.home (ascii name) c.kind
  guard (id == f)
  pure (f,{t with extra := {t.extra with methods := (f,c)::t.extra.methods}})

theorem installed {h name c f t} (ok : install h name c = some (f,t)) :
    retrieve f t.extra.methods = some c ∧
    LiteralMethod.refer t c.home (ascii name) c.kind = some f ∧
    ∃ u, LiteralMethod.install h (ascii name) c = some (f,u) ∧ t.nodes = u.nodes := by
  obtain ⟨⟨id,u⟩,made,ok⟩ := unpack ok
  obtain ⟨g,found,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases ok
  have eq := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded same)
  subst g
  exact ⟨LiteralMethod.registered ..,found,u,made,rfl⟩

def connect (h : Store) (home proto : ObjectId) : Option Store := do
  let (.normal true,t) ← Objects.Prototypes.set h home (some proto) | none
  pure t

theorem changed {h home proto t} (ok : connect h home proto = some t) :
    Objects.Prototypes.Modified h home (some proto) (.normal true,t) := by
  obtain ⟨⟨r,u⟩,set,ok⟩ := unpack ok
  cases r with
  | normal b =>
    cases b <;> cases ok
    exact Objects.Prototypes.set_sound set
  | _ => cases ok

theorem current {h home proto t} (ok : connect h home proto = some t) :
    (∃ o, t.node home = some o ∧ o.prototype = some proto) ∧
    t.extra = h.extra ∧
    (∀ i, i ≠ home → t.node i = h.node i) := by
  cases changed ok with
  | same hit edge => exact ⟨⟨_,hit,edge.symm⟩,rfl,fun _ _ => rfl⟩
  | change hit _ _ _ =>
    exact ⟨⟨_,Objects.Prototypes.replace_hit hit _,rfl⟩,rfl,
      fun _ ne => Objects.Prototypes.replace_other hit _ ne⟩

theorem still_bound {h name c f s proto t} (made : install h name c = some (f,s))
    (linked : connect s c.home proto = some t) :
    retrieve f t.extra.methods = some c ∧
    ∃ o, t.node c.home = some o ∧ o.prototype = some proto := by
  rw [(current linked).2.1]
  exact ⟨(installed made).1,(current linked).1⟩

end JsProof.Test262.LiteralSuper
