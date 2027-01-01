import FlowClassTagInstall

/-! Resolve the receiver of a projected field, checking every
    forwarding layer. Use its shape for the projection guard, but
    preserve the original receiver for the actual Get. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def builtin : Code V :=
  .read fun h =>
  fetch (h.node Brand.ordinary.prototype) fun o =>
  match o.own (key "toString") with
  | some (.data (.object id) ..) => insist (id == stringMethod) (.done (.object id))
  | _ => .blocked "missing toString intrinsic"

theorem builtin_effect (h) : Reads h builtin (intrinsic h) := by
  rw [builtin,Reads,effect,intrinsic]
  apply Reads.fetch
  intro o
  cases o.own (key "toString") with
  | none => rfl
  | some d =>
    cases d with
    | data v _ _ _ =>
      cases v with
      | object id =>
        dsimp only
        apply Reads.insist
        rfl
      | _ => rfl
    | accessor => rfl

def follow (i : ObjectId) : Nat → Code ObjectId
  | 0 => .blocked "exhausted proxy projection"
  | n+1 => .read fun h =>
    match link h i with
    | .ordinary => .done i
    | .revoked => .blocked "revoked projection"
    | .live target owner =>
      fetch (h.node owner) fun o =>
      insist ((o.own (key "get")).isNone && decide (o.prototype = objectParent)) <|
      fetch (h.node Brand.ordinary.prototype) fun proto =>
      insist (proto.own (key "get")).isNone (follow target n)

theorem followed (i n h) : Reads h (follow i n) (transparent h i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    dsimp only [Reads,follow,effect,transparent]
    cases link h i with
    | ordinary | revoked => rfl
    | live target owner =>
      dsimp only
      apply Reads.fetch
      intro o
      apply Reads.insist
      apply Reads.fetch
      intro proto
      exact (ih target).insist

def access (i : ObjectId) (k : Field) : Code V :=
  .read fun h =>
  (follow i h.nodes.length).bind fun actual =>
  insist (accessible h actual k) <|
  (reader.dispatch link i (key k.name) (.object i)).bind fun
    | .normal v => .done v
    | _ => .blocked "abrupt field access"

theorem accessed (i k h) :
    effect (access i k) h = field h i k := by
  have seen := followed i h.nodes.length h
  unfold Reads at seen
  rw [access,effect,sequence,seen,field]
  cases transparent h i h.nodes.length with
  | none => rfl
  | some actual =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases accessible h actual k with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,sequence,read_effect]
      cases ops.get h i (key k.name) (.object i) with
      | none => rfl
      | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def parent (i : ObjectId) : Code V :=
  .read fun h =>
  insist (decide (link h i = .ordinary)) <|
  (Flow.PrototypeGraph.objectGet realm (.object i)).bind fun
    | .normal v => .done v
    | _ => .blocked "no prototype result"

theorem parent_effect (i h) : effect (parent i) h = (do
    guard (decide (link h i = .ordinary))
    let (.normal v,t) ← Lineage.objectGet realm h (.object i) | none
    return (v,t)) := by
  rw [parent,effect]
  cases decide (link h i = .ordinary) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,sequence,Flow.PrototypeGraph.object_effect]
    cases Lineage.objectGet realm h (.object i) with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

end JsProof.Test262.ObjectTag.TagFlow
