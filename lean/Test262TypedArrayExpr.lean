import Test262TypedArrayRead

/-! Evaluation of references and argument lists. Only the fresh
prototype, descriptor objects and program allocations expose these
properties. The reader never upgrades a string name into a symbol. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects TypedArrays

private def localValue (name : String) : List (String × V) → Option V
  | [] => none
  | (key,v) :: tail => if name = key then some v else localValue name tail

def Store.lookup (h : Store) (name : String) : Option V :=
  if name = "TypedArray" then h.typedArray else localValue name h.locals

def Root.value (r : Root) (h : Store) : Option V := do
  let v ← h.lookup r.name
  if !r.prototype then return v
  guard (v = Objects.Value.object abstractId)
  return .object prototypeId

def accessor (base : ObjectId) (member : Member) : Option Entry := do
  match member with
  | .species =>
    guard (base = abstractId)
    resolve .species "[Symbol.species]"
  | .tag =>
    guard (base = prototypeId)
    resolve .getter "[Symbol.toStringTag]"
  | .named key =>
    guard (base = prototypeId ∧ key ≠ "[Symbol.toStringTag]")
    resolve .getter key
  | .iterator => none

-- Absent properties of %TypedArray%.prototype can be read as
-- undefined only after excluding the inherited Object.prototype keys.
def objectKeys : List String :=
  ["constructor","hasOwnProperty","isPrototypeOf","propertyIsEnumerable",
   "toLocaleString","toString","valueOf","__defineGetter__","__defineSetter__",
   "__lookupGetter__","__lookupSetter__","__proto__"]

def prototypeMember (h : Store) (member : Member) : Option Observation := do
  if let some getter := accessor prototypeId member then
    return ← enter h (.object prototypeId) [] getter.route
  match member with
  | .named name =>
    if name = "constructor" then return .returned (.object abstractId)
    if let some e := resolve .prototype name then return .returned (.object e.id)
    guard (!objectKeys.contains name)
    return .returned .undef
  | .iterator =>
    let e ← resolve .prototype "values"
    return .returned (.object e.id)
  | _ => none

def property (h : Store) (base : V) (member : Member) : Option Observation := do
  let .object id := base | none
  let node ← h.node id
  match node,member with
  | .prototype,_ => prototypeMember h member
  | .abstractCtor,.species =>
    let e ← accessor abstractId member
    enter h base [] e.route
  | .abstractCtor,.named "prototype" => return .returned (.object prototypeId)
  | .abstractCtor,.named "length" => return .returned (number 0)
  | .abstractCtor,.named "name" => return .returned (string "TypedArray")
  | .abstractCtor,.named name =>
    let e ← resolve .constructor name
    return .returned (.object e.id)
  | .method e,.named "length" => return .returned (number e.arity)
  | .method e,.named "name" => return .returned (string e.method.name)
  | .allocated (.descriptor e),.named "get" => return .returned (.object e.id)
  | .allocated (.descriptor _),.named "set" => return .returned .undef
  | .allocated (.typed _),_ =>
    let e ← accessor prototypeId member
    enter h base [] e.route
  | _,_ => none

def Ref.get (r : Ref) (h : Store) : Option (Observation × V) := do
  let base ← r.base.value h
  match r.member with
  | none => return (.returned base,.undef)
  | some m => return (← property h base m,base)

def Buffer.eval (h : Store) : Buffer → Option (V × Store)
  | .fresh n => some (h.allocate (.buffer (.live n)))
  | .named x => do return (← h.lookup x,h)

def Atom.eval (h : Store) : Atom → Option (V × Store)
  | .scalar x => do return (.primitive (← x.eval),h)
  | .ref r => do
    let (.returned v,_) ← r.get h | none
    return (v,h)
  | .plain => some (h.allocate .plain)
  | .array => some (h.allocate .array)
  | .symbol => some h.symbol
  | .function => some (h.allocate .function)
  | .concise => some ((h.push .plain).allocate .concise)
  | .arrayBuffer n => some (h.allocate (.buffer (.live n)))
  | .dataView b offset n => do
    let (.object id,t) ← b.eval h | none
    let .live size := t.load id | none
    guard (offset+n ≤ size)
    return t.allocate (.dataView id offset n)
  | .int8Array n =>
    some (.object (h.withBuffer .int8 n).next,h.withArray .int8 n)
  | .descriptor base key readGetter => do
    let .object id ← base.value h | none
    let getter ← accessor id key
    let (obj,t) := h.allocate (.descriptor getter)
    if readGetter then return (.object getter.id,t)
    return (obj,t)

def values (h : Store) : List Atom → Option (List V × Store)
  | [] => some ([],h)
  | x :: xs => do
    let (v,t) ← x.eval h
    let (vs,r) ← values t xs
    return (v :: vs,r)

inductive Evaluated : Store → List Atom → List V → Store → Prop where
  | nil : Evaluated h [] [] h
  | cons : Atom.eval h x = some (v,r) → Evaluated r xs vs t →
      Evaluated h (x :: xs) (v :: vs) t

variable {h t : Store} {args : List Atom} {actuals : List V}

theorem values_iff :
    values h args = some (actuals,t) ↔ Evaluated h args actuals t := by
  constructor
  · induction args generalizing h actuals with
    | nil => intro ok;cases ok;exact .nil
    | cons x xs ih =>
      intro eq
      rw [values] at eq
      cases one : x.eval h with
      | none => rw [one] at eq;cases eq
      | some pair =>
        obtain ⟨v,r⟩ := pair
        rw [one] at eq
        dsimp only [Bind.bind,Option.bind] at eq
        cases rest : values r xs with
        | none => rw [rest] at eq;cases eq
        | some pair =>
          obtain ⟨vs,last⟩ := pair
          rw [rest] at eq
          cases eq
          exact .cons one (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons one _ ih =>
      rw [values,one]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem initial_alias (h : Store) :
    h.lookup "TypedArray" = some (.object abstractId) := (harness_binding h).1

theorem string_is_not_symbol (i : ObjectId) :
    accessor i (.named "[Symbol.toStringTag]") = none := by
  rw [accessor]
  have bad : ¬(i = prototypeId ∧ "[Symbol.toStringTag]" ≠ "[Symbol.toStringTag]") :=
    fun eq => eq.2 rfl
  simp only [bad,guard,ite_false]
  rfl

theorem iterator_values (h : Store) :
    prototypeMember h .iterator = prototypeMember h (.named "values") := rfl

theorem absent_member {key : String} (h : Store)
    (missing : resolve .prototype key = none)
    (noGetter : accessor prototypeId (.named key) = none)
    (inherited : objectKeys.contains key = false) :
    prototypeMember h (.named key) = some (.returned .undef) := by
  have other : key ≠ "constructor" := by
    intro eq;rw [eq] at inherited;cases inherited
  rw [prototypeMember,noGetter]
  dsimp only
  rw [ite_eq_right other,missing]
  dsimp only
  rw [inherited];rfl

end JsProof.Test262.TypedArrayBrands
