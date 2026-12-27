import Test262TypedArrayPropertyRead

/-! Resolve the target independently of its requested attributes. Use
the intrinsic identities from the receiver model, including the two
aliases mandated for values and Array.prototype.toString. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayProperties
open Objects TypedArrayBrands BuiltinProbe

def readRef (h : Store) (target : Ref) : Option V := do
  let (.returned v,_) ← target.get h | none
  return v

def Operand.eval (h : Store) : Operand → Option V
  | .literal s => do return .primitive (← s.eval)
  | .read r => readRef h r
  | .metadata r key => do
    let .returned v ← property h (← readRef h r) (.named key) | none
    return v
  | .typeOf r => do return string (typeName h (← readRef h r))
  | .arrayToString => do
    let e ← resolve .prototype "toString"
    return .object e.id

def Setup.next (h : Store) : Setup → Option Store
  | .same actual expected => do
    let x ← actual.eval h
    let y ← expected.eval h
    guard (Properties.same x y)
    return h
  | .bind name initial => do
    let (none,t) ← step h (.bind name initial) | none
    return t

def setup (h : Store) : List Setup → Option Store
  | [] => some h
  | s :: rest => do setup (← s.next h) rest

def abstractMethod : Properties.Method := ⟨[],"TypedArray","TypedArray",0⟩

def methodCell (method : Properties.Method) (id : ObjectId) : Cell :=
  .data ⟨method,.method⟩ id

def memberCell (site : Site) (key : String) : Option Cell := do
  let entry ← resolve site key
  guard entry.data
  return methodCell entry.method entry.id

def functionCell (method : Properties.Method) (id : ObjectId) : Member → Option Cell
  | .named "length" => some (.data ⟨method,.length⟩ id)
  | .named "name" => some (.data ⟨method,.name⟩ id)
  | _ => none

def prototypeCell (key : Member) : Option Cell := do
  if let some getter := accessor prototypeId key then return .accessor getter.id
  match key with
  | .named "constructor" => return methodCell abstractMethod abstractId
  | .named name => memberCell .prototype name
  | .iterator => memberCell .prototype "values"
  | _ => none

def own (h : Store) (id : ObjectId) (key : Member) : Option Cell := do
  match ← h.node id with
  | .prototype => prototypeCell key
  | .abstractCtor =>
    match key with
    | .named "prototype" => return .fixed prototypeId
    | .named "name" | .named "length" => functionCell abstractMethod id key
    | .named name => memberCell .constructor name
    | .species => return .accessor (← accessor abstractId key).id
    | _ => none
  | .method e => functionCell e.method id key
  | _ => none

-- Symbols from a fresh realm are distinct from every string key.
def propertyKey : Member → Key
  | .named name => .string (Assignments.ascii name)
  | .iterator => .symbol 0
  | .tag => .symbol 1
  | .species => .symbol 2

def Address.location (h : Store) (a : Address) : Option (ObjectId × Key) := do
  let .object id ← readRef h a.target | none
  return (id,propertyKey a.key)

def Address.find (h : Store) (a : Address) : Option Place := do
  let (id,k) ← a.location h
  return ⟨id,k,← own h id a.key⟩

def Request.place (h : Store) : Request → Option Place
  | .data atSite _ => atSite.find h
  | .accessors first last => do
    let p ← first.find h
    guard ((← last.location h) = (p.holder,p.key))
    return p

def Claims.expected (h : Store) (claims : Claims) : Option Expectation := do
  let value ← match claims.value with
    | none => some none
    | some v => (v.eval h).map some
  return .data value claims.writable claims.enumerable claims.configurable

def Request.expectation (h : Store) : Request → Option Expectation
  | .data _ claims => claims.expected h
  | .accessors .. => some .hiddenConfigurable

theorem data_independent (h : Store) (atSite : Address) (x y : Claims) :
    (Request.data atSite x).place h = (Request.data atSite y).place h := rfl

theorem iterator_alias : prototypeCell .iterator = prototypeCell (.named "values") := rfl

theorem tag_is_symbol :
    propertyKey .tag ≠ propertyKey (.named "[Symbol.toStringTag]") ∧
    prototypeCell (.named "[Symbol.toStringTag]") = none := by
  exact ⟨(fun bad => by cases bad),rfl⟩

theorem toString_alias (h : Store) :
    Operand.eval h .arrayToString =
      readRef h ⟨⟨"TypedArray",true⟩,some (.named "toString")⟩ := rfl

theorem resolved_place {h : Store} {a : Address} {p : Place}
    (found : a.find h = some p) :
    a.location h = some (p.holder,p.key) ∧ own h p.holder a.key = some p.cell := by
  rw [Address.find] at found
  obtain ⟨⟨id,k⟩,loc,rest⟩ := Assign.bind_some_iff.mp found
  obtain ⟨cell,atId,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨loc,atId⟩

theorem accessor_pair {h : Store} {a b : Address} {p : Place}
    (found : (Request.accessors a b).place h = some p) :
    a.location h = some (p.holder,p.key) ∧ b.location h = a.location h ∧
      own h p.holder a.key = some p.cell := by
  rw [Request.place] at found
  obtain ⟨first,atSite,rest⟩ := Assign.bind_some_iff.mp found
  obtain ⟨next,other,more⟩ := Assign.bind_some_iff.mp rest
  by_cases same : next = (first.holder,first.key)
  · rw [guard,ite_eq_left same] at more
    subst next
    cases more
    obtain ⟨loc,entry⟩ := resolved_place atSite
    exact ⟨loc,other.trans loc.symm,entry⟩
  · rw [guard,ite_eq_right same] at more
    cases more

end JsProof.Test262.TypedArrayProperties
