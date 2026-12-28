import ObjectRegExpUnit
import ObjectRegExpNext
import ObjectArrayCreate

/-! Array allocation follows all mandatory lastIndex writes. This is
the projection for no captures and no d flag. It retains groups,
the original input, the index, and the single matched code unit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnit
open Values (Text)
open RegExpExec (zeroKey)

def indexKey := Key.string [105,110,100,101,120]
def inputKey := Key.string [105,110,112,117,116]
def groupsKey := Key.string [103,114,111,117,112,115]

def array (proto : ObjectId) (s : Text) (i u : Nat) : Object :=
  let a := Arrays.build (some proto) 1 []
  let b := a.put indexKey (.fresh (.primitive (.number (.ofNat i))))
  let c := b.put inputKey (.fresh (.primitive (.text s)))
  let d := c.put zeroKey (.fresh (.primitive (.text [u])))
  d.put groupsKey (.fresh .undef)

structure Entries (o : Object) (s : Text) (i u : Nat) : Prop where
  length : o.own Assign.lengthKey = some (Arrays.lengthDesc 1 true)
  element : o.own zeroKey = some (.fresh (.primitive (.text [u])))
  index : o.own indexKey = some (.fresh (.primitive (.number (.ofNat i))))
  input : o.own inputKey = some (.fresh (.primitive (.text s)))
  groups : o.own groupsKey = some (.fresh .undef)

theorem entries (proto : ObjectId) (s : Text) (i u : Nat) :
    Entries (array proto s i u) s i u := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {S : Type}
abbrev Answer := Option ObjectId
abbrev Position := Option (Nat × Nat)

def materialize (proto : ObjectId) (s : Text) (pos : Position) (h : Heap S) :
    Outcome S Answer :=
  match pos with
  | none => (.normal none,h)
  | some (i,u) =>
    let (k,t) := h.allocate (array proto s i u)
    (.normal (some k),t)

inductive Materialized (proto : ObjectId) (s : Text) (h : Heap S) :
    Position → Outcome S Answer → Prop where
  | absent : Materialized proto s h none (.normal none,h)
  | found : h.allocate (array proto s i u) = (j,t) → h.node j = none →
      t.node j = some (array proto s i u) → Entries (array proto s i u) s i u →
      Materialized proto s h (some (i,u)) (.normal (some j),t)

theorem materialize_iff {h : Heap S} :
    materialize proto s pos h = out ↔ Materialized proto s h pos out := by
  constructor
  · intro eq
    subst out
    cases pos with
    | none => exact .absent
    | some hit =>
      obtain ⟨i,u⟩ := hit
      exact .found rfl (h.allocate_fresh (array proto s i u)) (h.node_allocate (array proto s i u)) (entries ..)
  · intro ran
    cases ran with
    | absent => rfl
    | found alloc => rw [materialize,alloc]

end JsProof.Objects.RegExpUnit
