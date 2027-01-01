import FlowClassWithLiteral
import FlowClassInspectThen

/-! Allocate target, handler and wrapper in evaluation order. Revocable
    wrappers add a separate record used by subsequent revoke operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Query (Reads)

def source : Source → Code ObjectId
  | .name x => .read fun s => fetch (s.idOf x) .done
  | .literal o => literal [] o

theorem source_effect (a s) : effect (source a) s = s.source a := by
  cases a with
  | name x =>
    rw [source,effect,World.source]
    cases s.idOf x <;> rfl
  | literal o => exact literal_effect ..

def register (h : Handler) : Code ObjectId :=
  .read fun s =>
  let make := (fresh {}).bind fun i => .read fun t =>
    .write {t with handlers := (i,h)::t.handlers} (.done i)
  match h with
  | .reflect _ => insist (decide (s.helper = Helpers.logging)) make
  | _ => make

theorem register_effect (h s) : effect (register h) s = s.register h := by
  cases h with
  | reflect methods =>
    rw [register,effect,World.register]
    dsimp only
    cases decide (s.helper = Helpers.logging) <;> rfl
  | _ => rfl

def handler : Registration → Code ObjectId
  | .inline h => register h
  | .use x => .read fun s =>
    fetch (s.idOf x) fun i => fetch (find i s.handlers) fun _ => .done i

theorem handler_effect (h s) : effect (handler h) s = s.handler h := by
  cases h with
  | inline h => exact register_effect ..
  | use x =>
    rw [handler,effect,World.handler]
    apply Reads.visit
    intro i
    apply Reads.visit
    intro _
    rfl

def wrap (revocable : Bool) (a : Source) (h : Registration) : Code ObjectId :=
  (source a).bind fun owner =>
  .read fun t => fetch (t.ordinary owner) fun _ =>
  (handler h).bind fun id =>
  (fresh {}).bind fun proxy => .read fun u =>
  .write {u with wrappers := (proxy,{target := owner,handler := id})::u.wrappers} <|
  if revocable then
    (fresh {}).bind fun r => .read fun s =>
    .write {s with records := (r,proxy)::s.records} (.done r)
  else .done proxy

theorem wrap_effect (revocable a h s) :
    effect (wrap revocable a h) s = s.wrap revocable a h := by
  rw [wrap,sequence,source_effect,World.wrap]
  cases s.source a with
  | none => rfl
  | some p =>
    obtain ⟨owner,t⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    apply Reads.visit
    intro _
    rw [sequence,handler_effect]
    cases t.handler h with
    | none => rfl
    | some => cases revocable <;> rfl

def revoke (x : String) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun i =>
  fetch (find i s.records) fun p =>
  fetch (find p s.wrappers) fun slot =>
  .write {s with wrappers := (p,{slot with off := true})::s.wrappers} (.done ())

theorem revoke_effect (x s) : effect (revoke x) s = (s.revoke x).map receipt := by
  rw [revoke,effect,World.revoke]
  repeat (apply Flow.Linear.Gate.found; intro)
  rfl

end JsProof.Test262.ProxyWith.ScopeFlow
