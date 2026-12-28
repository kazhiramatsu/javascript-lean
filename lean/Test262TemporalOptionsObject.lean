import Test262TemporalOptionsRead

/-!
An ordinary literal or the null-prototype object created from a string
shorthand. Resolve even omitted options through the object model.
The hypothesis on Object.prototype excludes inherited option values
and getters while permitting unrelated own properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

variable {S : Type} {r : Realm} {w t : World S} {i j : ObjectId} {p : Program}
  {q : Request} {x : Text} {strict : Bool}

def fieldKey (f : Options.Field) : Key := GeneratorMeta.key f.name

def decode (key : Key) : Option Options.Field :=
  (fields ++ ([.relativeTo,.roundingIncrement,.timeZone] : List Options.Field)).find? (fun f => decide (fieldKey f = key))

theorem exact_key (k : Options.Field) : decode (fieldKey k) = some k := by cases k <;> rfl

theorem separate {a b : Options.Field} (ne : a ≠ b) : fieldKey a ≠ fieldKey b := by
  intro eq
  have same := congrArg decode eq
  rw [exact_key,exact_key] at same
  exact ne (Option.some.inj same)

def Clean (r : Realm) (w : World S) : Prop :=
  ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧ ∀ f, o.own (fieldKey f) = none

theorem Clean.preserved (h : Clean r w) (e : w.extendsHeap t) : Clean r t := by
  obtain ⟨o,node,rest⟩ := h
  exact ⟨o,(e.2 _ _ node).1,rest⟩

def Request.proto (q : Request) (r : Realm) : Option ObjectId :=
  if q.style = .shorthand then none else some r.objectProto

def data (x : Text) : Descriptor := .data (.primitive (.text x)) true true true

def Request.base (q : Request) (r : Realm) : Object :=
  let plain : Object := {prototype := q.proto r}
  if q.style = .microseconds then plain.put (fieldKey .smallestUnit) (data (Options.ascii "microsecond"))
  else plain

def Request.bag (q : Request) (r : Realm) (x : Text) : Object :=
  (q.base r).put (fieldKey q.key) (data x)

theorem Request.own (q : Request) (r : Realm) (x : Text) (f : Options.Field) :
    (q.bag r x).own (fieldKey f) = (q.lookup x f).map data := by
  unfold bag lookup
  by_cases same : f = q.key
  · rw [ite_eq_left same,same,Object.own_put]; rfl
  rw [ite_eq_right same,Object.own_put_other _ (separate same)]
  unfold base
  by_cases micro : q.style = .microseconds
  · rw [ite_eq_left micro]
    by_cases small : f = .smallestUnit
    · rw [ite_eq_left ⟨micro,small⟩,small,Object.own_put]; rfl
    rw [ite_eq_right (fun h => small h.2),Object.own_put_other _ (separate small)]
    rfl
  rw [ite_eq_right micro,ite_eq_right (fun h => micro h.1)]
  rfl

theorem Request.parent (q : Request) (r : Realm) (x : Text) :
    (q.bag r x).prototype = q.proto r := by
  unfold bag base
  split <;> rfl

def optionValue : Option Text → Objects.Value
  | none => .undef
  | some x => .primitive (.text x)

def Visible (w : World S) (j : ObjectId) (lookup : Options.Lookup) (f : Options.Field) : Prop :=
  ∀ calls, Get calls w.heap j (fieldKey f) (.object j) 2 (.normal (optionValue (lookup f)),w.heap)

theorem visible (h : Clean r w) (node : w.heap.node j = some (q.bag r x)) (f : Options.Field) :
    Visible w j (q.lookup x) f := by
  intro calls
  have own := q.own r x f
  cases hit : q.lookup x f with
  | some value =>
    rw [hit] at own
    exact ⟨_,Search.own node own,Objects.Read.data⟩
  | none =>
    rw [hit] at own
    have parent := q.parent r x
    unfold Request.proto at parent
    split at parent
    · exact ⟨_,Search.missing node own parent,Objects.Read.absent⟩
    obtain ⟨o,proto,root,no⟩ := h
    exact ⟨_,Search.parent node own parent (Search.missing proto (no f) root),Objects.Read.absent⟩

theorem created (h : Clean r w) (q : Request) (x : Text) :
    let v := w.push (q.bag r x) none
    let j := w.heap.nodes.length
    w.heap.node j = none ∧ v.heap.node j = some (q.bag r x) ∧ v.internal j = none ∧
      (∀ f, Visible v j (q.lookup x) f) ∧ w.extendsHeap v := by
  obtain ⟨fresh,node,blank,later⟩ := World.push_state w (q.bag r x) none
  exact ⟨fresh,node,blank,visible (h.preserved later) node,later⟩

end JsProof.Test262.TemporalOptions
