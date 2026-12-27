import Test262DataViewConstructCreate

/-! Observable constructor identity uses ordinary inherited [[Get]].
Only a real DataView prototype supplies the byteLength accessor.
Error constructors denote the original realm's error identities. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConstruct
open Objects DataViews Construction

def errorName (fault : Fault) : Option Answer :=
  match fault.error with
  | .typeError => some .type
  | .rangeError => some .range
  | .thrown (.object id) => if id = exception then some .test else none
  | _ => none

def capture : Except Fault View → Option Answer
  | .ok _ => some .null
  | .error fault => errorName fault

def caught (out : Output State) : Bool :=
  match capture out.1 with
  | none => false
  | some tag => decide (out.2.extra.expected = some tag)

def chosenCtor (obj : Bool) := if obj then objectCtor else viewCtor
def chosenProto (obj : Bool) := if obj then custom else defaultProto

def constructorRead (p : Program) (resources : Bool) (h : State) (v : View) (obj : Bool) : Bool :=
  let id := v.created.object
  match Objects.get (dispatch p resources) h id ctorKey (.object id) 3 with
  | some (.normal (.object ctor),_) => decide (ctor = chosenCtor obj)
  | _ => false

def prototypeRead (h : State) (v : View) (obj : Bool) : Bool :=
  match h.node v.created.object with
  | some node => decide (node.prototype = some (chosenProto obj))
  | none => false

def slots (v : View) : Slots := fun i =>
  if i = v.created.object then some v.slot else none

def expectedSize (h : State) (n : Option Nat) : Option Nat :=
  match n with
  | some i => some i
  | none =>
    match h.extra.expected with
    | some (.size i) => some i
    | _ => none

def byteLength (h : State) (v : View) (n : Option Nat) : Bool :=
  prototypeRead h v false &&
    match expectedSize h n with
    | none => false
    | some i =>
      match DataViews.get (slots v) (observe h) (.object v.created.object) .byteLength with
      | .ok x => decide (x = .primitive (.number (Values.Number.ofNat i)))
      | .error _ => false

def assertion (p : Program) (resources : Bool) (out : Output State) : Bool :=
  match p.expected with
  | .thrown name =>
    match out.1 with
    | .error fault => decide (errorName fault = some name)
    | _ => false
  | .captured => caught out
  | .prototype ctor proto =>
    match out.1 with
    | .ok v => constructorRead p resources out.2 v ctor && prototypeRead out.2 v proto
    | _ => false
  | .length ctor n =>
    match out.1 with
    | .ok v => constructorRead p resources out.2 v ctor && byteLength out.2 v n
    | _ => false

def flag (p : Program) (h : State) : Bool :=
  match p.called with
  | none => true
  | some b => decide (h.extra.called = b)

variable {p : Program} {h : State} {v : View} {obj : Bool} {resources : Bool}

theorem constructor_iff :
    constructorRead p resources h v obj = true ↔
    ∃ t, Get (dispatch p resources) h v.created.object ctorKey (.object v.created.object) 3
      (.normal (.object (chosenCtor obj)),t) := by
  constructor
  · intro ok
    rw [constructorRead] at ok
    dsimp only at ok
    split at ok
    · rename_i ctor t hit
      have eq : ctor = chosenCtor obj := of_decide_eq_true ok
      exact ⟨t,get_iff.mpr (eq ▸ hit)⟩
    · cases ok
  · rintro ⟨t,read⟩
    rw [constructorRead]
    dsimp only
    rw [get_iff.mp read];exact decide_eq_true rfl

theorem prototype_iff : prototypeRead h v obj = true ↔
    ∃ o, h.node v.created.object = some o ∧ o.prototype = some (chosenProto obj) := by
  rw [prototypeRead]
  constructor
  · intro ok
    split at ok
    · exact ⟨_,by assumption,of_decide_eq_true ok⟩
    · cases ok
  · rintro ⟨o,hit,parent⟩
    rw [hit];exact decide_eq_true parent

theorem length_iff : byteLength h v n = true ↔
    prototypeRead h v false = true ∧ ∃ i, expectedSize h n = some i ∧
      DataViews.get (slots v) (observe h) (.object v.created.object) .byteLength =
        .ok (.primitive (.number (Values.Number.ofNat i))) := by
  rw [byteLength,Bool.and_eq_true]
  constructor
  · rintro ⟨read,ok⟩
    split at ok
    · cases ok
    · rename_i i got
      split at ok
      · rename_i x value
        exact ⟨read,i,got,value.trans (congrArg Except.ok (of_decide_eq_true ok))⟩
      · cases ok
  · rintro ⟨read,i,got,value⟩
    refine ⟨read,?_⟩
    rw [got,value];exact decide_eq_true rfl

theorem caught_iff {out : Output State} :
    caught out = true ↔ ∃ tag, capture out.1 = some tag ∧ out.2.extra.expected = some tag := by
  rw [caught]
  constructor
  · intro ok
    split at ok
    · cases ok
    · exact ⟨_,by assumption,of_decide_eq_true ok⟩
  · rintro ⟨tag,got,expect⟩
    rw [got];exact decide_eq_true expect

theorem default_constructor (reg : Region) (fn : Object) (p : Program) (resources : Bool) :
    let pair := (projection fn reg).allocate (parent defaultProto)
    Get (dispatch p resources) pair.2 pair.1 ctorKey (.object pair.1) 3
      (.normal (.object viewCtor),pair.2) := get_iff.mpr rfl

theorem custom_constructor (reg : Region) (fn : Object) (p : Program) (resources : Bool) :
    let pair := (projection fn reg).allocate (parent custom)
    Get (dispatch p resources) pair.2 pair.1 ctorKey (.object pair.1) 3
      (.normal (.object objectCtor),pair.2) := get_iff.mpr rfl

end JsProof.Test262.DataViewConstruct
