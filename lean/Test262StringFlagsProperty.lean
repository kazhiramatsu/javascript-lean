import Test262StringFlagsLookup

/-! Own and prototype changes use Object.defineProperty and ordinary
Set. The fresh descriptor and its optional getter are distinct objects.
The writable/configurable pair is used by repeated redefinition scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringFlags
open Objects
open Values (Datum)
open PrimitiveHome (key)
open StringScripts (World proto State)
open Objects.Properties (Hooks)

inductive Attribute where
  | data (value : Datum) (modifiable : Bool)
  | getter (body : Getter)
  deriving Repr, Lean.ToExpr

def attributes (r : Realm) : Attribute → ObjectId × Realm
  | .data d modifiable =>
    let fields := if modifiable then
      [(key "writable",Descriptor.fresh (.primitive (.flag true))),
       (key "configurable",Descriptor.fresh (.primitive (.flag true)))] else []
    let (a,h) := r.heap.allocate (proto 0 ((key "value",.fresh (.primitive d)) :: fields))
    (a,{r with heap := h})
  | .getter body =>
    let (a,h) := r.heap.allocate (proto 0)
    let (g,t) := h.allocate {}
    let out := t.setNode a (proto 0 [(key "get",.fresh (.object g))])
    (a,⟨out,{r.scope with callbacks := (g,body) :: r.scope.callbacks}⟩)

def hooks (s : Scope) : Hooks State :=
  ⟨getter s,fun h i => callable h (.object i) || s.callbacks.any (fun p => p.1 == i)⟩

def define (r : Realm) (i : ObjectId) (k : Key) (attr : Attribute) : Option Realm := do
  let (a,t) := attributes r attr
  let (.normal (.object j),h) ← Objects.Properties.defineProperty .object (hooks t.scope)
    t.heap 3 (.object i) k (.object a) | none
  if i = j then return {t with heap := h} else none

def Defined (r : Realm) (i : ObjectId) (k : Key) (attr : Attribute) (u : Realm) :=
  let a := attributes r attr
  u.scope = a.2.scope ∧
  ∃ d t before after, Objects.Properties.toDescriptor (hooks a.2.scope)
      a.2.heap 3 (.object a.1) = some (.normal d,t) ∧
    d.valid = true ∧ t.node i = some before ∧ Objects.Properties.Applied before k d after ∧
    u.heap.node i = some after ∧ u.heap = t.setNode i after ∧
    after.prototype = before.prototype ∧ ∀ q, q ≠ k → after.own q = before.own q

theorem defined (ok : define r i k attr = some u) : Defined r i k attr u := by
  unfold define at ok
  dsimp only at ok
  obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next j h =>
    split at rest
    next eq =>
      subst j
      cases rest
      let a := attributes r attr
      obtain ⟨d,t,before,after,desc,valid,old,applied,node,put⟩ :=
        Objects.Properties.successful_definition (hooks:=hooks a.2.scope)
          (h:=a.2.heap) (fuel:=3) (v:=.object a.1) (k:=k) hit
      exact ⟨rfl,d,t,before,after,desc,valid,old,applied,node,put,applied.frame.1,
        applied.frame.2.2⟩
    next => cases rest
  next => cases rest

def throwing (h : World) : World :=
  let (i,t) := h.allocate {}
  {t with extra.bodies := (i,⟨none,.raise⟩) :: t.extra.bodies}

inductive Change where
  | define (k : Key) (attr : Attribute)
  | assignThrow (k : Key)
  deriving Repr, Lean.ToExpr

def alter (r : Realm) (i : ObjectId) : Change → Option Realm
  | .define k attr => define r i k attr
  | .assignThrow k => do
    let (.normal true,t) ← Objects.set (getter r.scope) (throwing r.heap) i k
      (.object r.heap.nodes.length) (.object i) 3 | none
    return {r with heap := t}

inductive Altered (r : Realm) (i : ObjectId) : Change → Realm → Prop where
  | property : Defined r i k attr t → Altered r i (.define k attr) t
  | method : Objects.Set (getter r.scope) (throwing r.heap) i k
      (.object r.heap.nodes.length) (.object i) 3 (.normal true,t) →
      Altered r i (.assignThrow k) {r with heap := t}

theorem altered (ok : alter r i change = some t) : Altered r i change t := by
  cases change with
  | define => exact .property (defined ok)
  | assignThrow =>
    obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next => cases rest; exact .method (set_iff.mpr hit)
    next => cases rest

end JsProof.Test262.StringFlags
