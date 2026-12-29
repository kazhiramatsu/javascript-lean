import Test262JSONContext

/-! Recover nested parse records by synchronizing the original text
with the JSON construction heap. A row is installed only after its
children. A reference is a row number, never an object's heap id or
a value-based search. Reject duplicate member names in this reader. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONOrigin
open Objects JSONSlice
open Values (Text)
open GeneratorMeta (V Store)
open JSONGrammar (token trim)

abbrev Book := List Node

def lookup : Book → Nat → Option Node
  | [],_ => none
  | row::older,id => if id = older.length then some row else lookup older id

def table (book : Book) : Reviver.Records := fun id => (lookup book id).map Node.record

structure Fragment where
  root : Node
  rows : Book
  tail : Text

def Fragment.edition (f : Fragment) := Reviver.Edition.es2026 (table f.rows) (some f.root.record)

structure Members where
  refs : Edges
  rows : Book
  tail : Text

inductive Lead where
  | closed (tail : Text)
  | property (name : Text) (tokenBody : Text)

def opening (o : Object) (xs : Text) : Option (Bool × Text) := do
  match trim xs with
  | 91::rest => guard (o.prototype = some 1); return (true,rest)
  | 123::rest => guard (o.prototype = some 0); return (false,rest)
  | _ => none

def lead (array : Bool) (refs : Edges) (xs : Text) : Option Lead := do
  let first::rest := trim xs | none
  if first = (if array then 93 else 125) then return .closed rest
  let tail ← if refs.isEmpty then some (first::rest)
             else if first = 44 then some (trim rest) else none
  if array then return .property (Reviver.index refs.length) tail
  let (.scalar (.text name),after) ← token tail | none
  let 58::after := trim after | none
  guard ((refFor name refs).isNone)
  return .property name after

def value (o : Object) (name : Text) : Option V :=
  match o.own (.string name) with
  | some (.data v true true true) => some v
  | _ => none

theorem fresh_slot {o name v} (ok : value o name = some v) :
    o.own (.string name) = some (.fresh v) := by
  unfold value at ok
  cases slot : o.own (.string name) with
  | none => rw [slot] at ok; cases ok
  | some d =>
    rw [slot] at ok
    cases d with
    | accessor => cases ok
    | data old w e c =>
      cases w <;> cases e <;> cases c <;> cases ok
      rfl

abbrev Reader := Book → V → Text → Option Fragment

def collect (read : Reader) (o : Object) (array : Bool) :
    Nat → Edges → Book → Text → Option Members
  | 0,_,_,_ => none
  | n+1,refs,book,xs => do
    match ← lead array refs xs with
    | .closed tail => return ⟨refs,book,tail⟩
    | .property name body =>
      let v ← value o name
      let child ← read book v body
      collect read o array n ((name,child.rows.length)::refs)
        (child.root::child.rows) child.tail

def step (h : Store) (read : Reader) (book : Book) (v : V) (xs : Text) :
    Option Fragment := do
  match v with
  | .symbol _ => none
  | .primitive d =>
    let (node,tail) ← scalar xs
    guard (decide (node.value = .primitive d))
    return ⟨node,book,tail⟩
  | .object i =>
    let o ← h.node i
    let (array,rest) ← opening o xs
    let parts ← collect read o array 257 [] book rest
    let raw ← cut (trim xs) parts.tail
    return ⟨⟨.object i,raw,parts.refs⟩,parts.rows,parts.tail⟩

def scan (h : Store) : Nat → Reader
  | 0 => fun _ _ _ => none
  | n+1 => step h (scan h n)

def capture (h : Store) (v : V) (xs : Text) : Option Fragment := do
  let f ← scan h 64 [] v xs
  guard (decide (trim f.tail = []))
  return f

end JsProof.Test262.JSONOrigin
