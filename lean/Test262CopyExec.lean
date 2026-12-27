import Test262CopyLiteral

/-! The callback observes the constructed object by identity. Enumerating
Object.keys counts only own enumerable string keys and never invokes a
getter. Reads can run getters. The property helper's final deletion is
visible to later tests in the same callback. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Values Objects

def keys (o : Object) : List Key :=
  o.ownKeys.filter fun k =>
    match k with
    | .symbol _ => false
    | .string _ => (o.own k).any Descriptor.enumerable

def read (h : Realm) (i : ObjectId) (k : Key) : Option (V × Realm) := do
  let (.normal v,t) ← get callbacks h i k (.object i) h.nodes.length | none
  return (v,t)

def Observation.eval (h : Realm) : Observation → Option (V × Realm)
  | .property id name => do
    let i ← h.lookup id
    let (k,t) ← name.eval h
    read t i k
  | .symbolText name => do
    let i ← h.lookup "obj"
    let (.symbol sym,t) ← read h i (.string name) | none
    let label ← Realm.label t sym
    return (.primitive (.text (Assignments.ascii "Symbol(" ++ label ++ [41])),t)
  | .keyCount id => do
    let o ← h.node (← h.lookup id)
    return (num (keys o).length,h)
  | .owns id name => do
    let i ← h.lookup id
    let (k,t) ← name.eval h
    let o ← t.node i
    return (.primitive (.flag (o.own k).isSome),t)
  | .flag => do return (.primitive (.flag (← h.extra.flag)),h)
  | .count => do return (num (← h.extra.count),h)

def compare (h : Realm) (x : Observation) (expected : V) : Option Realm :=
  (x.eval h).bind fun (v,t) => if Properties.same v expected then some t else none

-- propertyHelper chooses an adjacent integer moving towards zero, and
-- uses 1 when the old value is zero. These receivers are ordinary records.
def trial (n : Nat) : V := num (if n = 0 then 1 else n-1)

def expectation (p : Property) : Option Nat :=
  match p.member with
  | .data (.constant (.integer n)) =>
    if p.enumerable && p.writable && p.configurable then some n else none
  | _ => none

def Test.eval (h : Realm) : Test → Option Realm
  | .same x lit => CopyScripts.compare h x lit.eval
  | .identical x name =>
    (h.lookup name).bind fun i => CopyScripts.compare h x (.object i)
  | .compare expected =>
    if h.extra.log = some (expected.map Literal.eval) then some h else none
  | .verify name p =>
    (h.lookup "obj").bind fun i =>
      (expectation p).bind fun n => CopyScripts.verify h i name (num n) (trial n)

def runTests (h : Realm) : List Test → Option Realm
  | [] => some h
  | t :: tail => (t.eval h).bind fun next => runTests next tail

-- In each admitted invocation the argument list is a singleton. Apply
-- obtains it from a pristine singleton array containing that same object.
-- No setup declaration or observation can provide an alternative callee.
def accepts : Form → Bool
  | .call | .construct | .apply => true
  | .array => false

def execute (s : Statement) : Option Realm :=
  (setup initial s.setup).bind fun h =>
    (literal h s.entries).bind fun (id,t) => runTests (remember t "obj" id) s.body

def Statement.check (profile : Profile) (s : Statement) : Bool :=
  helpers profile s.body && accepts s.form && (execute s).isSome && decide (0+s.bump = s.expected)

def check (profile : Profile) : List Statement → Bool
  | [s] => s.check profile
  | _ => false

end JsProof.Test262.CopyScripts
