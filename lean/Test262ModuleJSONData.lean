import Test262ModuleJSONLex
import Test262NumberText

/-!
Construct raw JSON data on the ordinary heap. A parent is allocated
only after its children, with no user code during parsing. In JSON even
a repeated "__proto__" is an ordinary data key. Array indices advance
in source order and never pass the maximum array index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects
open GeneratorMeta (V Store key num)
namespace Data

def initial : Store := ⟨[{}, {prototype := some 0}], ()⟩

inductive Shape where
  | record | array
  deriving Repr, DecidableEq

def Shape.close : Shape → Char
  | .array => ']'
  | .record => '}'

def Shape.base : Shape → Object
  | .record => {prototype := some 0}
  | .array => ({prototype := some 1} : Object).put (key "length")
      (.data (num 0) true false false)

def label (shape : Shape) (i : Nat) (cs : Input) : Option (Key × Input) := do
  match shape with
  | .array =>
    guard (i < 4294967295)
    return (.string (NumberText.digits i),cs)
  | .record =>
    let '"'::cs := cs | none
    let (name,t) ← string cs.length cs
    let ':'::t := trim t | none
    return (.string name,t)

def insert (shape : Shape) (i : Nat) (o : Object) (k : Key) (v : V) : Object :=
  let next := o.put k (.fresh v)
  match shape with
  | .array => next.put (key "length") (.data (num (i+1)) true false false)
  | .record => next

abbrev ReadValue := Store → Input → Option (V × Store × Input)

def finish (h : Store) (o : Object) (cs : Input) : V × Store × Input :=
  let (id,h) := h.allocate o
  (.object id,h,cs)

-- An empty container can close before its first entry. A comma must
-- be followed by another entry, including in arrays.
def entries (shape : Shape) (readValue : ReadValue) :
    Nat → Nat → Object → ReadValue
  | 0,_,_,_,_ => none
  | n+1,i,o,h,cs => do
    let (name,afterKey) ← label shape i (trim cs)
    let (v,h,afterValue) ← readValue h afterKey
    let o := insert shape i o name v
    let c::t := trim afterValue | none
    if c == shape.close then return finish h o t
    guard (c = ',')
    entries shape readValue n (i+1) o h t

def container (shape : Shape) (readValue : ReadValue) (h : Store) (cs : Input) :
    Option (V × Store × Input) := do
  let c::t := trim cs | none
  if c == shape.close then return finish h shape.base t
  entries shape readValue cs.length 0 shape.base h cs

def read : Nat → ReadValue
  | 0,_,_ => none
  | n+1,h,cs => do
    match trim cs with
    | '{'::t => container .record (read n) h t
    | '['::t => container .array (read n) h t
    | '"'::t =>
      let (text,t) ← string t.length t
      return (.primitive (.text text),h,t)
    | 'n'::'u'::'l'::'l'::t => return (.primitive .null,h,t)
    | 'f'::'a'::'l'::'s'::'e'::t => return (.primitive (.flag false),h,t)
    | 't'::'r'::'u'::'e'::t => return (.primitive (.flag true),h,t)
    | t =>
      let (x,t) ← number t
      return (.primitive (.number x),h,t)

def parse (h : Store) (source : String) : Option (V × Store) := do
  let (v,h,left) ← read (source.utf8ByteSize+1) h (bytes source)
  guard (decide (trim left = []))
  return (v,h)

theorem consumed {h source v heap} (ok : parse h source = some (v,heap)) :
    ∃ tail, read (source.utf8ByteSize+1) h (bytes source) = some (v,heap,tail) ∧
      trim tail = [] := by
  unfold parse at ok
  obtain ⟨⟨a,b,tail⟩,body,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,endOfInput,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨tail,body,of_decide_eq_true (acceptedGuard endOfInput)⟩

theorem own (i o k v) :
    (insert .record i o k v).own k = some (.fresh v) := Object.own_put _ _ _

theorem proto_is_data (o : Object) (i v) :
    let r := insert .record i o (key "__proto__") v
    r.prototype = o.prototype ∧ r.own (key "__proto__") = some (.fresh v) :=
  ⟨rfl,own _ _ _ _⟩

theorem length (o : Object) (i k v) : (insert .array i o k v).own (key "length") =
    some (.data (num (i+1)) true false false) := Object.own_put _ _ _

theorem element {k : Key} (ne : k ≠ key "length") (o : Object) (i v) :
    (insert .array i o k v).own k = some (.fresh v) := by
  rw [insert,Object.own_put_other _ ne,Object.own_put]

theorem keeps (h : Store) (o : Object) (left : Input) {i old}
    (before : h.node i = some old) :
    (finish h o left).2.1.node i = some old :=
  Heap.allocate_preserves before o

end Data

end JsProof.Test262.ModuleJSON
