import Test262PromiseDictionaryRecordsInput

/-!
For the proxy case [[OwnPropertyKeys]] forwards, then the own descriptor trap returns undefined without touching its target. The ordinary proxy invariant still decides whether that answer is legal. No accessor on a skipped property can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryRecords
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary.Inputs (World collect read plain trap)
open PromiseDictionaryNative (Input)
def descriptorTrap := key "getOwnPropertyDescriptor"

def lookupTrap (h : Store) (owner : ObjectId) (name : Key) : Outcome Unit (Option ObjectId) :=
  match read h owner name with
  | some (.primitive .undef) => (.normal none,h)
  | some (.object id) => if id = trap then (.normal (some id),h) else (.typeError,h)
  | _ => (.typeError,h)

def hooks (proxy target handler : ObjectId) : Proxies.Hooks Unit :=
  {Proxies.inert with
   link := fun _ i => if i = proxy then .live target handler else .ordinary
   lookup := fun h owner m => match m with
     | .keys => lookupTrap h owner (key "ownKeys")
     | .own => lookupTrap h owner descriptorTrap
     | _ => (.typeError,h)
   own := fun h f owner input _ =>
     if f = trap ∧ owner = handler ∧ input = target then (.normal .missing,h)
     else (.typeError,h)}

def hiddenByTrap (s : World) (target : ObjectId) : Option Input :=
  let (handler,t) := container s (plain.put descriptorTrap (.fresh (.object trap)))
  let (proxy,u) := container t plain
  collect (hooks proxy target handler) u proxy

def prepare (source : Source) : Option Input := do
  let (id,s) ← allocate source
  match source.origin with
  | .proxy => hiddenByTrap s id
  | _ => collect Proxies.inert s id

theorem omission {o : Object} {k : Key} {d : Descriptor} (bound : o.own k = some d) :
    Proxies.honorsOwn o k none = true ↔ d.configurable = true ∧ o.extensible = true :=
  Proxies.hide_iff bound

theorem ignore {hooks : Proxies.Hooks Unit} {s : World} {id k d t}
    (own : Proxies.own hooks s.heap id k = some (.normal d,t))
    (skip : d.any Descriptor.enumerable = false) (ks : List Key) :
    PromiseDictionary.Inputs.select hooks s id (k::ks) =
      PromiseDictionary.Inputs.select hooks s id ks := by
  rw [PromiseDictionary.Inputs.select,PromiseDictionary.Inputs.hidden own skip]
  cases PromiseDictionary.Inputs.select hooks s id ks <;> rfl

theorem ignore_inside {hooks : Proxies.Hooks Unit} {s : World} {id k d t}
    (own : Proxies.own hooks s.heap id k = some (.normal d,t))
    (skip : d.any Descriptor.enumerable = false) (before after : List Key) :
    PromiseDictionary.Inputs.select hooks s id (before ++ k::after) =
      PromiseDictionary.Inputs.select hooks s id (before ++ after) := by
  induction before with
  | nil => exact ignore own skip _
  | cons x xs ih =>
    rw [List.cons_append,List.cons_append,PromiseDictionary.Inputs.select,
      PromiseDictionary.Inputs.select]
    exact congrArg (fun ys => do
      let head ← PromiseDictionary.Inputs.readItem hooks s id x
      let tail ← ys
      return head.toList ++ tail) ih

theorem ordinary_omission {s : World} {id : ObjectId} {o : Object} {k : Key}
    (hit : s.heap.node id = some o) (hidden : (o.own k).any Descriptor.enumerable = false)
    (before after : List Key) :
    PromiseDictionary.Inputs.select Proxies.inert s id (before ++ k::after) =
      PromiseDictionary.Inputs.select Proxies.inert s id (before ++ after) := by
  refine ignore_inside (d:=o.own k) (t:=s.heap) ?_ hidden before after
  unfold Proxies.own Proxies.dispatch
  dsimp only [Proxies.inert]
  rw [hit]
  rfl

theorem getter_throws (h : Store) (receiver : V) :
    PromiseDictionary.Inputs.calls PromiseDictionary.Inputs.poison receiver [] h =
      (.throwValue (.object h.nodes.length),(h.allocate plain).2) := rfl
end JsProof.Test262.PromiseDictionaryRecords
