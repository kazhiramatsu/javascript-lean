import ObjectArrayConcatStream
import Test262RangeSplit

/-! A single-realm concat profile. Array.prototype.constructor is present.
The built-in species getter is pristine. An explicit constructor object
can supply a species getter or a nullish species. Unknown constructor
calls are unsupported instead of being inferred to throw. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ConcatScripts
open Objects

abbrev V := Objects.Value
abbrev State := SearchEffects.State
abbrev Realm := SearchEffects.Realm
def key : Key := .string (Assignments.ascii "concat")
def ctorKey : Key := .string (Assignments.ascii "constructor")

-- Zero and one are reserved well-known symbols. User Symbol() values
-- get fresh ids at or above the initial object-table length.
def spreadKey : Key := .symbol 0
def speciesKey : Key := .symbol 1
def slot := SearchEffects.initial.nodes.length

def initial : Realm :=
  let (i,h) := SearchEffects.initial.allocate (CallbackScripts.routine 1)
  let o := (h.node ArrayScripts.arrayProto).getD {}
  let a := o.put ctorKey (.data (.object ArrayScripts.arrayCtor) true false true)
  h.setNode ArrayScripts.arrayProto (a.put key (.data (.object i) true false true))

theorem intrinsic : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype","concat"] ⟨["Array","prototype"],"concat","concat",1⟩ := by rfl

theorem installed :
    search initial ArrayScripts.arrayProto key 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object slot) true false true⟩) ∧
    search initial ArrayScripts.arrayProto ctorKey 1 =
      some (some ⟨ArrayScripts.arrayProto,.data (.object ArrayScripts.arrayCtor) true false true⟩) ∧
    initial.node slot = some (CallbackScripts.routine 1) ∧ 1 < initial.nodes.length :=
  ⟨rfl,rfl,rfl,by decide⟩

def branded (h : Realm) (i : ObjectId) := ArrayScripts.isArray (SearchEffects.project h) i

def fresh (h : Realm) (len : Nat) := CallbackScripts.allocate h 0 len

def prototypeKey : Key := .string (Assignments.ascii "prototype")

def failFunction (h : Realm) (fault : SearchEffects.Fault) : V × Realm :=
  let (i,t) := SearchEffects.register h (.simple ⟨[],.fail fault⟩)
  let (proto,u) := t.allocate (SearchScripts.plain.put ctorKey (.data (.object i) true false true))
  let routine := SearchEffects.routine.put prototypeKey (.data (.object proto) true false false)
  (.object i,u.setNode i routine)

-- The only user-defined constructor with an admitted body throws
-- immediately. Its fresh receiver and the call log precede the error.
def failConstruct (h : Realm) (i : ObjectId) : Option (Outcome State ObjectId) := do
  let .simple ⟨[],.fail fault⟩ ← SearchEffects.findBody h i | none
  let f ← h.node i
  let .data (.object p) .. ← f.own prototypeKey | none
  let (receiver,t) := h.allocate {prototype := some p}
  return SearchEffects.raised (SearchEffects.note t i (.object receiver)) fault

theorem fail_trace {h : Realm} {i : Nat} {out : Outcome State ObjectId}
    (ok : failConstruct h i = some out) :
    ∃ fault obj p writable enumerable config receiver t,
      SearchEffects.findBody h i = some (.simple ⟨[],.fail fault⟩) ∧ h.node i = some obj ∧
      obj.own prototypeKey = some (.data (.object p) writable enumerable config) ∧
      h.allocate {prototype := some p} = (receiver,t) ∧
      out = SearchEffects.raised (SearchEffects.note t i (.object receiver)) fault := by
  obtain ⟨body,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases body with
  | simple program =>
    obtain ⟨actions,result⟩ := program
    cases actions with
    | nil =>
      cases result with
      | fail e =>
        obtain ⟨f,found,tail⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨d,own,last⟩ := Assign.bind_some_iff.mp tail
        cases d with
        | data v _ _ _ =>
          cases v with
          | object p =>
            cases last
            exact ⟨e,f,p,_,_,_,_,_,read,found,own,rfl,rfl⟩
          | _ => cases last
        | _ => cases last
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def construct (h : Realm) (len : Nat) : V → Option (Outcome State ObjectId)
  | .primitive .undef | .primitive .null => fresh h len
  | .object i =>
    if i = ArrayScripts.arrayCtor then fresh h len
    else if SearchEffects.ordinary h i || SearchEffects.pureObject h i then some (.typeError,h)
    else failConstruct h i
  | _ => some (.typeError,h)

def through (h : Realm) (len : Nat) : V → Option (Outcome State ObjectId)
  | .primitive .undef => fresh h len
  | .object c =>
    -- Array[Symbol.species] is the built-in identity getter. Bindings
    -- that mutate or replace the Array constructor are excluded.
    if c = ArrayScripts.arrayCtor then fresh h len
    else (SearchEffects.getProperty h c speciesKey).bind fun out =>
      Outcome.bind out fun value t => construct t len value
  | _ => some (.typeError,h)

def allocate (h : Realm) (i : ObjectId) (len : Nat) : Option (Outcome State ObjectId) :=
  if branded h i then
    (SearchEffects.getProperty h i ctorKey).bind fun result =>
      Outcome.bind result fun value t => through t len value
  else fresh h len

def ops : ArrayConcat.Ops State :=
  ⟨{ RangeScripts.ops with edit := { EditScripts.ops with allocate } },0,
    fun h i => some (.normal (branded h i),h)⟩

variable {h t : Realm} {i c len : Nat} {x e : V}

theorem skips_constructor (plain : branded h i = false) :
    ops.range.edit.allocate h i len = fresh h len := by
  change allocate h i len = _
  rw [allocate,plain]
  rfl

theorem constructor_read (array : branded h i = true)
    (read : SearchEffects.getProperty h i ctorKey = some (.normal x,t)) :
    ops.range.edit.allocate h i len = through t len x := by
  change allocate h i len = _
  rw [allocate,array]
  rw [read]
  rfl

theorem constructor_throws (array : branded h i = true)
    (read : SearchEffects.getProperty h i ctorKey = some (.throwValue e,t)) :
    ops.range.edit.allocate h i len = some (.throwValue e,t) := by
  change allocate h i len = _
  rw [allocate,array]
  rw [read]
  rfl

theorem species_read (different : c ≠ ArrayScripts.arrayCtor)
    (read : SearchEffects.getProperty h c speciesKey = some (.normal x,t)) :
    through h len (.object c) = construct t len x := by
  rw [through,ite_eq_right different,read]
  rfl

theorem species_throws (different : c ≠ ArrayScripts.arrayCtor)
    (read : SearchEffects.getProperty h c speciesKey = some (.throwValue e,t)) :
    through h len (.object c) = some (.throwValue e,t) := by
  rw [through,ite_eq_right different,read]
  rfl

theorem null_distinction (h : Realm) (n : Nat) :
    through h n (.primitive .null) = some (.typeError,h) ∧
    construct h n (.primitive .null) = fresh h n := ⟨rfl,rfl⟩

theorem defaults
    (read : SearchEffects.getProperty h i spreadKey = some (.normal .undef,t)) :
    ArrayConcat.spreadable ops h i = some (.normal (branded t i),t) :=
  ArrayConcat.default_brand (ops := ops) read

theorem forced
    (read : SearchEffects.getProperty h i spreadKey = some (.normal x,t))
    (explicit : x ≠ .undef) :
    ArrayConcat.spreadable ops h i = some (.normal (ArrayCallback.truth x),t) :=
  ArrayConcat.explicit_flag (ops := ops) read explicit

end JsProof.Test262.ConcatScripts
