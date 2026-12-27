import Test262EnumerateInput

/-!
EnumerableOwnProperties rechecks descriptors after each getter call.
The only setter body admitted by this profile is empty. A callback outside
the model stops evaluation with a sentinel that cannot satisfy throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Effect.apply (h : World) (receiver : ObjectId) : Effect → Option World
  | .none => some h
  | .remove k => removeField h receiver k
  | .hide k => install h receiver k {enumerable := some false}
  | .write Option.none k v => setField h receiver k v
  | .write (some x) k v => do setField h (← resolve h x) k v

def callback (h : World) (fn : ObjectId) : Option Getter :=
  (h.extra.getters.find? fun e => e.1 == fn).map Prod.snd

def invoke (h : World) (fn : ObjectId) (receiver : V) (args : List V) :
    Option (V × World) := do
  let .object i := receiver | none
  let [] := args | none
  let body ← callback h fn
  return (body.result,← body.effect.apply h i)

def call : Calls Context := fun fn receiver args h =>
  match invoke h fn receiver args with
  | some (v,t) => (.normal v,t)
  | none => (.throwValue .undef,h)

def ops : Objects.Enumerate.Ops Context := Objects.Enumerate.ordinary factory call box

variable {h t : World} {fn i : ObjectId} {g : Getter} {k : Key} {v : V}

theorem getter (hit : callback h fn = some g) (ran : g.effect.apply h i = some t) :
    call fn (.object i) [] h = (.normal g.result,t) := by
  rw [call,invoke,hit]
  dsimp only [Option.bind,Bind.bind]
  rw [ran];rfl

theorem getter_removes (hit : callback h fn = some g) (body : g.effect = .remove k)
    {o d} (node : h.node i = some o) (slot : o.own k = some d)
    (configurable : d.configurable = true) :
    ∃ post next, call fn (.object i) [] h = (.normal g.result,post) ∧
      post.node i = some next ∧ next.own k = none := by
  obtain ⟨erased,present,absent⟩ := Properties.delete_present node slot configurable
  refine ⟨_,_,getter hit ?_,present,absent⟩
  rw [body,Effect.apply,removeField,erased];rfl

theorem getter_effects (hit : callback h fn = some g)
    (returned : call fn (.object i) [] h = (.normal v,t)) :
    v = g.result ∧ g.effect.apply h i = some t := by
  rw [call,invoke,hit] at returned
  dsimp only [Option.bind,Bind.bind] at returned
  cases run : g.effect.apply h i with
  | none => rw [run] at returned; cases returned
  | some post => rw [run] at returned; cases returned; exact ⟨rfl,rfl⟩
end JsProof.Test262.Enumerate
