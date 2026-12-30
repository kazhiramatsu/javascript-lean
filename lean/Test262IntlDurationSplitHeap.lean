import Test262IntlDurationSplitControl
import ObjectIntlDurationWrites
import Test262IntlDurationTimeTables

/-!
One initialized formatter, the ordered units array and an immutable
zero template. Each trial allocates a new target and updates only that
target while sequentially depositing the remainder into smaller units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open Intl.Duration
open Intl.Digits.Access (literal Walk walk plain)
open IntlDurationTime (Period periods)
open IntlDurationPower (service)
open IntlDurationReject (Stable stable)
open GeneratorMeta (ascii key)
open IntlBrand (r)

def list := periods.map fun k => Objects.Value.primitive (.text (ascii k.axis.name))
def table := ArrayJoin.Dense.array id list
def heap := extend (service.created.allocate table).2 (blank.bag false)

structure Well (h : Store) : Prop where
  service : Stable IntlDurationPower.service h
  names : h.node 12 = some table
  zero : h.node 13 = some (literal (blank.bag false))

theorem original : Well heap :=
  ⟨((stable service).allocate table).allocate _,rfl,rfl⟩

variable {h t : Store} {i : ObjectId} {q : Trial} {p : Parts}

theorem Well.kept (ok : Well h) (same : Keeps h t) : Well t :=
  ⟨⟨same.nodes ok.service.root,same.nodes ok.service.parent,same.nodes ok.service.receiver⟩,
    same.nodes ok.names,same.nodes ok.zero⟩

theorem Well.units (ok : Well h) : Intl.ResultTable.Readable h 12 list :=
  Iteration.Indexed.Literal.dense _ ok.names (by decide)

structure Loaded (call : Calls Unit) (h : Store) (q : Trial) (t : Store) : Prop where
  template : Spread h 13 blank
  actual : (literal (blank.bag false)).put (Intl.Options.field q.largest.axis.name)
    (.fresh (.primitive (.number (.ofNat (lead q.largest))))) =
    literal ((initial q.largest).parts.bag false)
  updated : Writes call h.nodes.length (extend h ((initial q.largest).parts.bag false))
    (initial q.largest) q.steps t
  object : t.node h.nodes.length = some (literal (q.final.parts.bag false))
  held : Keeps h t

theorem load (call : Calls Unit) (ok : Well h) (pass : Score q) :
    ∃ t, Loaded call h q t := by
  let init := (initial q.largest).parts
  have node : (extend h (init.bag false)).node h.nodes.length = some (literal (init.bag false)) :=
    h.node_allocate _
  obtain ⟨t,steps,done⟩ := pass.later.execute call node
  have preserved : Keeps h t := by
    constructor
    intro j o n
    rw [steps.kept j (Nat.ne_of_lt (Heap.node_lt n))]
    exact (added h init).nodes n
  exact ⟨t,spread ok.service.root ok.zero,
    insert_at _ _ _ (active (positive q.largest)),steps,done,preserved⟩

structure Output (h : Store) (i : ObjectId) (p : Parts) (neg expect : Bool) : Prop where
  address : h.node i = some (literal (p.bag neg))
  method : ∀ call, Get call h 11 (key "format") (.object 11) 2 (.normal (.object r.function),h)
  receiver : ∀ A (k : Intl.Entry.After Unit A),
    Intl.enter service.slots service.service.name (.object 11) [.object i] h k = k 11 [.object i] h
  reads : ∀ call, Walk call h i (literal (p.bag neg)) (order.map Axis.name)
  converted : Converted (literal (p.bag neg)) order {} false ⟨order,finish (p.record neg) true⟩
  completed : (p.record neg).valid = expect
  result : ∀ render, run render (p.bag neg) = some (returns render expect (p.record neg))
  diagnostic : ∀ call, Walk call h i (literal (p.bag neg)) ("toJSON"::bagOrder)

theorem output (ok : Well h) {neg expected}
    (node : h.node i = some (literal (p.bag neg))) (exact_ : Precise p)
    (cert : (p.record neg).valid = expected) : Output h i p neg expected := by
  have read := walk (h:=h) (i:=i) (o:=literal (p.bag neg))
  have f := called ok.service.root (exact_.evaluated neg) cert
  refine ⟨node,?_,fun _ k => Intl.accepts ((IntlUnboundMethods.installed service).branded
    IntlBrand.empty) k,fun c => read c ok.service.root node (plain _) _,f.checked.exactFields,
    cert,f.effect,fun c => read c ok.service.root node (plain _) _⟩
  intro callback
  exact ⟨_,.parent ok.service.receiver rfl rfl (.own ok.service.parent (Object.own_put _ _ _)),.data⟩

end JsProof.Test262.IntlDurationSplit
