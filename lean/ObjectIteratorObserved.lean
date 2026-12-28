import ObjectIteratorWrapper
import ObjectProxyDispatch

/-!
ECMA-262 (2025) §§7.4.5, 10.5.1, 10.5.8 and 27.1.3.2.1.
Specialization to an absent @@iterator on a live proxy, a data-only
handler on the prototype path, and an ordinary target that is not
an Iterator instance. The cached record retains the proxy, although
prototype traversal starts at the target's prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Observed
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open From (Handle Config)
variable {S : Type}

def protoKey : Key := .string [103,101,116,80,114,111,116,111,116,121,112,101,79,102]

/-- The getPrototypeOf trap must be absent on the handler. The proxy
is observed afresh after all effects of @@iterator and next. -/
def forwarded (px : Proxies.Hooks S) (cfg : Config) (h : Heap S)
    (i : ObjectId) : Option ObjectId := do
  let .live target handler := px.link h i | none
  let .ordinary := px.link h target | none
  let somePath ← search h handler protoKey h.nodes.length
  guard somePath.isNone
  let .false ← Lineage.contains h target cfg.iterProto | none
  return target

structure Forwarded (px : Proxies.Hooks S) (cfg : Config) (h : Heap S) (i t : ObjectId) : Prop where
  live : ∃ handler, px.link h i = .live t handler ∧
    ∀ call : Calls S, Get call h handler protoKey (.object handler) h.nodes.length (.normal .undef,h)
  target : px.link h t = .ordinary
  absent : ¬ Reach h t cfg.iterProto

variable {px : Proxies.Hooks S} {cfg : Config} {h k z : Heap S} {i t : ObjectId}
  {ops : Hooks S}

theorem forwarded_sound (ok : forwarded px cfg h i = some t) :
    Forwarded px cfg h i t := by
  unfold forwarded at ok
  cases link : px.link h i with
  | live target handler =>
    rw [link] at ok
    dsimp only at ok
    cases targetRule : px.link h target with
    | ordinary =>
      rw [targetRule] at ok
      obtain ⟨hit,read,rest⟩ := Assign.bind_some_iff.mp ok
      cases hit with
      | some found => cases rest
      | none =>
        change (do let .false ← Lineage.contains h target cfg.iterProto | none
                   return target) = some t at rest
        obtain ⟨b,path,eq⟩ := Assign.bind_some_iff.mp rest
        cases b with
        | true => cases eq
        | false =>
          cases eq
          refine ⟨⟨handler,link,fun call => ?_⟩,targetRule,
            fun reached => Bool.false_ne_true ((Lineage.contains_iff path).mpr reached)⟩
          apply get_iff.mpr
          rw [get,read]
          rfl
    | _ => rw [targetRule] at ok; cases ok
  | _ => rw [link] at ok; cases ok

def acquire (px : Proxies.Hooks S) (ops : Hooks S) (cfg : Config) (h : Heap S)
    (i : ObjectId) : Option (Handle × Heap S) := do
  let (.normal (.primitive .undef),after) ←
    Proxies.get px ops.call h i (.symbol cfg.symbol) (.object i) | none
  let (.normal next,beforeWrap) ← Proxies.get px ops.call after i nextKey (.object i) | none
  let _ ← forwarded px cfg beforeWrap i
  return From.wrap cfg beforeWrap ⟨i,next⟩

def Acquired (px : Proxies.Hooks S) (ops : Hooks S) (cfg : Config) (h : Heap S)
    (i : ObjectId) (w : Handle) (z : Heap S) : Prop :=
  ∃ after next beforeWrap target,
    Proxies.get px ops.call h i (.symbol cfg.symbol) (.object i) = some (.normal .undef,after) ∧
    Proxies.get px ops.call after i nextKey (.object i) = some (.normal next,beforeWrap) ∧
    Forwarded px cfg beforeWrap i target ∧ From.wrap cfg beforeWrap ⟨i,next⟩ = (w,z)

theorem acquired {w : Handle} (ok : acquire px ops cfg h i = some (w,z)) :
    Acquired px ops cfg h i w z := by
  obtain ⟨⟨exit,after⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases exit with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | undef =>
        obtain ⟨⟨res,tmp⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
        cases res with
        | normal next =>
          obtain ⟨target,pass,eq⟩ := Assign.bind_some_iff.mp rest
          exact ⟨_,_,_,_,first,second,forwarded_sound pass,Option.some.inj eq⟩
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

theorem retained {w : Handle} (ok : Acquired px ops cfg h i w z) :
    ∃ (tmp : Heap S) (m : Value), tmp.node w.id = none ∧ z.node w.id = some {prototype := some cfg.wrapperProto} ∧
      w.slot = some ⟨i,m⟩ := by
  obtain ⟨_,m,tmp,_,_,_,_,made⟩ := ok
  cases made
  exact ⟨tmp,m,tmp.allocate_fresh {prototype := some cfg.wrapperProto},tmp.node_allocate {prototype := some cfg.wrapperProto},rfl⟩

def leave (px : Proxies.Hooks S) (ops : Hooks S) (root : ObjectId) (h : Heap S) :
    Option Record → Option (Outcome S Value)
  | none => From.apply ops root h none .leave
  | some r =>
    (Proxies.get px ops.call h r.iterator returnKey (.object r.iterator)).bind fun got =>
      some (From.afterReturn ops root r.iterator got)

theorem unbranded (px : Proxies.Hooks S) (ops : Hooks S) (root : ObjectId) (h : Heap S) :
    leave px ops root h none = some (.typeError,h) := rfl

theorem leave_iff {root r out} :
    leave px ops root h (some r) = some out ↔
    ∃ got, Proxies.get px ops.call h r.iterator returnKey (.object r.iterator) = some got ∧
      From.afterReturn ops root r.iterator got = out := by
  rw [leave,Assign.bind_some_iff]
  constructor
  · rintro ⟨got,read,eq⟩
    exact ⟨got,read,Option.some.inj eq⟩
  · rintro ⟨got,read,rfl⟩
    exact ⟨got,read,rfl⟩

end Observed

end JsProof.Objects.Iteration
