import Test262SuppressionMessage

/-! A helper call checks a hidden writable data property or a frozen prototype. The write, restore, and delete tests update the heap used by the following statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ResourceInspect (Fields)
def trial := str "unlikelyValue"
abbrev calls := ResourceStack.calls .sync

/-- Resolve the only nonliteral value in a descriptor against the global. -/
def resolve (h : World) : ResourceInspect.Expression → Option V
  | .literal v => some v
  | .constructor => read h 2 "SuppressedError"
  | .disposal => none

def matchesFields (h : World) (f : Fields) (v : V) (w : Bool) : Bool :=
  decide (f.writable = some w ∧ f.enumerable = some false ∧ f.configurable = some w ∧
      v ≠ trial) &&
    match f.value with
    | some e => w && decide (resolve h e = some v)
    | none => !w

def restored (h : World) (i : ObjectId) (k : Key) (o : Object) (v : V) : World × Object :=
  let changed := o.put k (Resources.hidden trial)
  let back := changed.put k (Resources.hidden v)
  ((h.setNode i changed).setNode i back,back)

def deleted (h : World) (i : ObjectId) (k : Key) (o : Object) (v : V) : World :=
  let (t,back) := restored h i k o v
  t.setNode i (back.erase k)

theorem writable {h : World} {i o k v}
    (node : h.node i = some o) (own : o.own k = some (Resources.hidden v)) :
    Properties.Probed calls h i k v trial true (deleted h i k o v) := by
  let changed := o.put k (Resources.hidden trial)
  let u := h.setNode i changed
  let back := changed.put k (Resources.hidden v)
  have next : u.node i = some changed := Heap.node_setNode node _
  have hit : changed.own k = some (Resources.hidden trial) := o.own_put _ _
  have found : (u.setNode i back).node i = some back := Heap.node_setNode next _
  have again : back.own k = some (Resources.hidden v) := changed.own_put _ _
  obtain ⟨done,last,missing⟩ := Properties.delete_present found again rfl
  exact ⟨o,_,back,_,node,own,⟨_,.own node own,.data⟩,Properties.hidden node own,
    ⟨u,trial,⟨_,.own node own,.data (.replace node own)⟩,⟨_,.own next hit,.data⟩,
      (Properties.same_iff _ _).mpr rfl,.inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩,
    found,again,done,last,missing⟩

def probe (h : World) (i : ObjectId) (k : Key) (f : Fields) : Option World := do
  let o ← h.node i
  let .data v w false c ← o.own k | none
  guard (w = c)
  guard (matchesFields h f v w)
  return if w then deleted h i k o v else h

inductive Probe (h : World) (i : ObjectId) (k : Key) (f : Fields) : World → Prop
  | mutable : matchesFields h f v true = true →
      Properties.Probed calls h i k v trial true t → Probe h i k f t
  | fixed : matchesFields h f v false = true →
      Constants.FrozenProbe calls h i k v trial → Probe h i k f h

theorem probed {h i k f t} (ok : probe h i k f = some t) : Probe h i k f t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,own,checked⟩ := Assign.bind_some_iff.mp rest
  cases d with
  | accessor => cases checked
  | data v w e c =>
    cases e with
    | true => cases checked
    | false =>
      obtain ⟨⟨⟩,eq,run⟩ := Assign.bind_some_iff.mp checked
      obtain ⟨⟨⟩,fields,last⟩ := Assign.bind_some_iff.mp run
      have same : w = c := gate.mp eq
      subst c
      have valid : matchesFields h f v w = true := gate.mp fields
      cases last
      cases w with
      | true => exact .mutable valid (writable node own)
      | false =>
        have diff := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2
        exact .fixed valid (Constants.frozen_probe calls node own diff)

end JsProof.Test262.Suppression
