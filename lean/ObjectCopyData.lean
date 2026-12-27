import ObjectAssignOrdinary

/-! CopyDataProperties for ordinary targets, ECMA-262 (2025) §§7.3.5–6,
7.3.25 and 13.2.5. The source uses a replaceable internal-method
interface. The write action is bound here to CreateDataProperty, so a
target setter is never called. The source descriptor is checked afresh
after every earlier access. Exclusions apply before descriptor lookup. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Copy
open Assign

variable {S : Type}

-- Any existing configurable property can be replaced by a fresh data
-- descriptor. Only a missing property requires extensibility.
def canCreate (o : Object) (k : Key) : Bool :=
  match o.own k with
  | some d => d.configurable
  | none => o.extensible

def create (h : Heap S) (i : ObjectId) (k : Key) (v : Value) : Option (Outcome S Bool) :=
  (h.node i).map (fun o =>
    if canCreate o k then (.normal true,h.setNode i (o.put k (.fresh v)))
    else (.normal false,h))

def operations (source : Ops S) : Ops S := {source with write := create}

def retaining : List Key → List Key → List Key
  | [], all => all
  | first :: rest, all => all.filter (fun k => !((first :: rest).any (fun q => decide (k = q))))

def copy (i j : ObjectId) (excluded : List Key) : Plan Unit :=
  .step (.keys j) (fun keys => each (copyKey i j) (retaining excluded keys))

def program (i : ObjectId) (source : Value) (excluded : List Key) : Plan Unit :=
  match source with
  | .primitive .undef | .primitive .null => .done ()
  | value => (toObject value).bind (fun j => copy i j excluded)

def run (ops : Ops S) (h : Heap S) (i : ObjectId) (source : Value) (excluded : List Key) :=
  (program i source excluded).run (operations ops) h

def Copies (ops : Ops S) (h : Heap S) (i : ObjectId) (source : Value) (excluded : List Key)
    (out : Trace S Unit) : Prop :=
  Executes (operations ops) h (program i source excluded) out

variable {h after : Heap S} {i j : ObjectId} {o : Object} {k : Key} {v source : Value}
    {ops : Ops S} {excluded : List Key} {t u : Trace S Unit}

theorem allowed (node : h.node i = some o) (ok : canCreate o k = true) (v : Value) :
    create h i k v = some (.normal true,h.setNode i (o.put k (.fresh v))) := by
  simp only [create,node,Option.map_some,ok,ite_true]

theorem refused (node : h.node i = some o) (bad : canCreate o k = false) (v : Value) :
    create h i k v = some (.normal false,h) := by
  simp only [create,node,Option.map_some,bad,Bool.false_eq_true,ite_false]

theorem getter_replaced {g s : Option ObjectId} {e : Bool}
    (node : h.node i = some o) (hit : o.own k = some (.accessor g s e true)) (v : Value) :
    create h i k v = some (.normal true,h.setNode i (o.put k (.fresh v))) :=
  allowed node (by rw [canCreate,hit]; rfl) v

theorem locked {d : Descriptor} (node : h.node i = some o)
    (hit : o.own k = some d) (fixed : d.configurable = false) (v : Value) :
    create h i k v = some (.normal false,h) :=
  refused node (by rw [canCreate,hit]; exact fixed) v

theorem missing {o : Object} (node : h.node i = some o) (absent : o.own k = none)
    (v : Value) : create h i k v =
      some (.normal o.extensible,if o.extensible then h.setNode i (o.put k (.fresh v)) else h) := by
  cases extensible : o.extensible with
  | false => exact refused node (by rw [canCreate,absent]; exact extensible) v
  | true => exact allowed node (by rw [canCreate,absent]; exact extensible) v

theorem frame (ok : create h i k v = some (.normal true,after)) :
    after.extra = h.extra ∧ (∀ j, j ≠ i → after.node j = h.node j) ∧
    ∃ before final, h.node i = some before ∧ after.node i = some final ∧
      final.own k = some (.fresh v) ∧ final.prototype = before.prototype ∧
      final.extensible = before.extensible ∧ (∀ q, q ≠ k → final.own q = before.own q) ∧
      final.creationOrder =
        if (before.own k).isSome then before.creationOrder else before.creationOrder ++ [k] := by
  cases node : h.node i with
  | none => rw [create,node] at ok; cases ok
  | some o =>
    cases possible : canCreate o k with
    | false => rw [refused node possible] at ok; cases ok
    | true =>
      rw [allowed node possible] at ok
      cases ok
      exact ⟨rfl,fun _ diff => Heap.node_setNode_other _ diff _,o,_,rfl,Heap.node_setNode node _,
        o.own_put _ _,rfl,rfl,fun _ diff => o.own_put_other diff _,o.creationOrder_put _ _⟩

theorem copies_iff : run ops h i source excluded = some t ↔ Copies ops h i source excluded t :=
  run_iff

theorem Copies.deterministic (one : Copies ops h i source excluded t)
    (two : Copies ops h i source excluded u) : t = u := Executes.deterministic one two

theorem Copies.replay (steps : Copies ops h i source excluded t) :
    Replay (operations ops) h t.events t.heap := Executes.replay steps

theorem nullish (ops : Ops S) (h : Heap S) (i : ObjectId) (excluded : List Key) :
    run ops h i (.primitive .null) excluded = some ⟨.normal (),h,[]⟩ ∧
    run ops h i (.primitive .undef) excluded = some ⟨.normal (),h,[]⟩ := ⟨rfl,rfl⟩

theorem ordinary_program (ops : Ops S) (h : Heap S) (i j : ObjectId) :
    run ops h i (.object j) [] = (copyObject i j).run (operations ops) h := rfl

end JsProof.Objects.Copy
