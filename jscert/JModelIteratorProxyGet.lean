import JModelIteratorFromApply
import JModelIteratorFromHandle
import FlowClassProxyGet
import ObjectIteratorObserved

/-!
Read proxy properties with explicit trap code. Lookup uses the live handler and checks invariants against the target after trap effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProxy
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey)
open Iteration
variable {S : Type}

abbrev V := Objects.Value
abbrev Trap (S : Type) := ObjectId → ObjectId → ObjectId → Key → V →
  Code (Heap S) (Objects.Completion V)

def Models (px : Proxies.Hooks S) (read : Trap S) : Prop :=
  ∀ f receiver target key self h,
    effect (read f receiver target key self) h = some (px.read h f receiver target key self)

def proxyGet (px : Proxies.Hooks S) (read : Trap S) (call : Calls S) (id : ObjectId)
    (key : Key) (self : V) : Code (Heap S) (Objects.Completion V) :=
  Flow.ProxyEffect.get px.link id (fun i => emit fun h => px.lookup h i .read) read call key self

theorem get_eq {px : Proxies.Hooks S} {read : Trap S} (ok : Models px read)
    (call : Calls S) (id : ObjectId) (key : Key) (self : V) (h : Heap S) :
    effect (proxyGet px read call id key self) h = Proxies.get px call h id key self := by
  unfold proxyGet
  apply Flow.Linear.effect_of_implements
  apply Flow.ProxyEffect.get_iff
  · intro i s r t
    rw [Flow.Linear.runs_iff,emit_effect]
  · intro f receiver target name x s r t
    rw [Flow.Linear.runs_iff,ok]

def direct (px : Proxies.Hooks S) : Trap S :=
  fun f receiver target key self => emit fun h => px.read h f receiver target key self

theorem direct_models (px : Proxies.Hooks S) : Models px (direct px) := fun _ _ _ _ _ _ => rfl

def forward (px : Proxies.Hooks S) (cfg : Config) (id : ObjectId) : Code (Heap S) ObjectId :=
  .read fun h => match px.link h id with
    | .live target handler => match px.link h target with
      | .ordinary =>
        fetch (search h handler Observed.protoKey h.nodes.length) fun path =>
          insist path.isNone <| fetch (Lineage.contains h target cfg.iterProto) fun
            | false => .done target
            | true => .blocked "expected a target outside Iterator.prototype"
      | _ => .blocked "expected an ordinary target"
    | _ => .blocked "expected a live proxy"

theorem forward_eq (px : Proxies.Hooks S) (cfg : Config) (id : ObjectId) (h : Heap S) :
    effect (forward px cfg id) h = (Observed.forwarded px cfg h id).map (fun t => (t,h)) := by
  rw [forward,effect,Observed.forwarded]
  cases px.link h id with
  | live target handler =>
    dsimp only
    cases px.link h target with
    | ordinary =>
      dsimp only
      rw [Flow.Linear.lookup]
      cases search h handler Observed.protoKey h.nodes.length with
      | none => rfl
      | some path =>
        cases path with
        | some _ => rfl
        | none =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases Lineage.contains h target cfg.iterProto with
          | none => rfl
          | some b => cases b <;> rfl
    | _ => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorProxy
