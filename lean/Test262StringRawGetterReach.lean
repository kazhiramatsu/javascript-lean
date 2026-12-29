import ObjectStringRawPrefix
import Test262StringRaw

/-! Reach an exact raw, length or indexed property. At an index the
entire earlier prefix has completed, including conversion effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawGetter
open Objects
open StringScripts (World getter)

abbrev operations := JsProof.Test262.StringRaw.ops

inductive Site where
  | raw | length | index (k : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.key : Site → Key
  | .raw => Objects.StringRaw.rawKey
  | .length => Assign.lengthKey
  | .index k => Assign.indexKey k

def nested (h : World) (root : ObjectId) : Option (ObjectId × World) := do
  let (.normal (.object i),t) ← operations.base.get h root Objects.StringRaw.rawKey | none
  return (i,t)

theorem nested_read (ok : nested h root = some (i,t)) :
    operations.base.get h root Objects.StringRaw.rawKey = some (.normal (.object i),t) := by
  obtain ⟨⟨c,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal v =>
    cases v with
    | object => cases done;exact hit
    | _ => cases done
  | _ => cases done

def reach (h : World) (root target : ObjectId) : Site → Option World
  | .raw => if root = target then some h else none
  | .length => do
    let (i,t) ← nested h root
    if i = target then some t else none
  | .index k => do
    let (.normal p,t) ← Objects.StringRaw.prepare operations h (.object root) | none
    if p.source = target ∧ k < p.count ∧ k < 64 then
      Objects.StringRaw.preceding operations target t 0 [] k
    else none

inductive Reached (h : World) (root : ObjectId) : ObjectId → Site → World → Prop where
  | raw : Reached h root root .raw h
  | length : Get getter h root Objects.StringRaw.rawKey (.object root) h.nodes.length
      (.normal (.object target),t) → Reached h root target .length t
  | index : Objects.StringRaw.Prepared operations h (.object root) (.normal ⟨target,n⟩,t) →
      k < n → k < 64 → Objects.StringRaw.Preceding operations target t 0 [] k u →
      Reached h root target (.index k) u

theorem reached (ok : reach h root target site = some u) : Reached h root target site u := by
  cases site with
  | raw =>
    rw [reach] at ok
    split at ok
    next same => cases same;cases ok;exact .raw
    next => cases ok
  | length =>
    obtain ⟨⟨i,t⟩,found,done⟩ := Assign.bind_some_iff.mp ok
    dsimp only at done
    split at done
    next same =>
      cases same
      cases done
      exact .length (JsProof.Test262.StringRaw.read_iff.mp (nested_read found))
    next => cases done
  | index k =>
    obtain ⟨⟨c,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal p =>
      obtain ⟨i,n⟩ := p
      dsimp only at rest
      split at rest
      next good =>
        obtain ⟨rfl,inside,room⟩ := good
        exact .index (Objects.StringRaw.prepare_iff.mp ready) inside room
          (Objects.StringRaw.preceding_iff.mp rest)
      next => cases rest
    | _ => cases rest

theorem Reached.fires (ok : Reached h root target site u)
    (bad : operations.base.get u target site.key = some (.throwValue e,t)) :
    Objects.StringRaw.invoke operations h (.object root) [] 64 = some (.throwValue e,t) := by
  cases ok with
  | raw => exact Objects.StringRaw.raw_throws bad
  | length hit =>
    exact Objects.StringRaw.length_throws (JsProof.Test262.StringRaw.read_iff.mpr hit) bad
  | index prepared inside room prior =>
    exact Objects.StringRaw.next_throws prepared prior bad inside room

end JsProof.Test262.StringRawGetter
