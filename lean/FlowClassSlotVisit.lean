import FlowClassSlotEnter

/-! The descriptor script visits each prototype once per unit of
    fuel. Non-enumerable own keys still shadow inherited strings. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

open Flow.Linear.Query (Reads)

def own (o : Object) (seen : List Key) : List Key → Code (List Key)
  | [] => .done []
  | k::ks =>
    if DescriptorScripts.visible o seen k then
      (own o seen ks).bind fun rest => .done (k :: rest)
    else own o seen ks

theorem own_effect (o seen ks h) :
    effect (own o seen ks) h = some (ks.filter (DescriptorScripts.visible o seen),h) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [own,List.filter_cons]
    cases DescriptorScripts.visible o seen k with
    | false => exact ih
    | true =>
      rw [ite_eq_left rfl,sequence,ih]; rfl

def collect (i : ObjectId) (seen : List Key) : Nat → Code (List Key)
  | 0 => .blocked "prototype visit exhausted"
  | n+1 =>
    .read fun h => fetch (h.node i) fun o =>
    (own o seen o.ownKeys).bind fun first =>
    match o.prototype with
    | none => .done first
    | some parent =>
      (collect parent (o.ownKeys ++ seen) n).bind fun later => .done (first ++ later)

theorem collect_effect (i seen n h) : Reads h (collect i seen n) (keys h i seen n) := by
  induction n generalizing i seen with
  | zero => rfl
  | succ n ih =>
    rw [collect,keys]
    apply Reads.fetch
    intro o
    rw [Reads,sequence,own_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases o.prototype with
    | none => rfl
    | some parent => exact (ih parent (o.ownKeys ++ seen)).map

-- The helper requires the own descriptor separately. The string
-- branch of DescriptorScripts.enumerable returns membership directly.
def inspect (i : ObjectId) (k : Key) : Code Bool :=
  .read fun h => fetch (h.node i) fun o =>
  match k with
  | .symbol _ => .done ((o.own k).any Descriptor.enumerable)
  | .string _ =>
    (collect i [] h.nodes.length).bind fun ks => .done (ks.contains k)


theorem inspect_effect (i k h) : Reads h (inspect i k) (enumerable h i k) := by
  rw [inspect,enumerable]
  apply Reads.fetch
  intro o
  cases k with
  | symbol => rfl
  | string key =>
    exact (collect_effect i [] h.nodes.length h).map

end JsProof.Test262.ArgumentScripts.MapFlow
