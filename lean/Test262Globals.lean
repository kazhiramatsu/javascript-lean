import Test262Methods

/-! ECMA-262 (2025) §§18–19. Global functions and constructor metadata
use the ordinary function name and length descriptors. The arities here
come from the standard signatures and explicit length clauses, separately
from the source, the Test262 expectations and the observed engine.
The method-only table used by the nonconstructor profile stays unchanged. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties

def intrinsicArity : String → Option Nat
  -- §19.2
  | "eval" | "isFinite" | "isNaN" | "parseFloat" | "decodeURI" | "decodeURIComponent"
  | "encodeURI" | "encodeURIComponent" => some 1
  | "parseInt" => some 2
  -- §19.3 and §§20–28. Object, Function, Date, Array and the concrete
  -- typed array constructors use their explicit length properties.
  | "Symbol" | "Iterator" | "Map" | "Set" | "WeakMap" | "WeakSet" => some 0
  | "Array" | "ArrayBuffer" | "BigInt" | "Boolean" | "DataView" | "Error" | "EvalError"
  | "FinalizationRegistry" | "Function" | "Number" | "Object" | "Promise" | "RangeError"
  | "ReferenceError" | "SharedArrayBuffer" | "String" | "SyntaxError" | "TypeError"
  | "URIError" | "WeakRef" => some 1
  | "AggregateError" | "Proxy" | "RegExp" => some 2
  | "BigInt64Array" | "BigUint64Array" | "Float16Array" | "Float32Array" | "Float64Array"
  | "Int8Array" | "Int16Array" | "Int32Array" | "Uint8Array" | "Uint8ClampedArray"
  | "Uint16Array" | "Uint32Array" => some 3
  | "Date" => some 7
  | _ => none

private def intrinsicAt (owner : List String) (name : String) : Table :=
  match intrinsicArity name with
  | none => []
  | some n => [⟨owner,name,name,n⟩]

-- An empty owner means the global function itself is the receiver of
-- a name or length check. A global-object check uses its own property
-- whose value is that same function object. Script-level this and
-- globalThis are interpreted in a fresh ordinary global environment.
def familyAt : List String → String → Table
  | [], _ => []
  | [root], key =>
    if key = "name" ∨ key = "length" then intrinsicAt [] root
    else if root = "this" ∨ root = "globalThis" then intrinsicAt [root] key
    else standard root
  | root :: _ :: _, _ => standard root

def familyWithGlobals : List Statement → Table
  | [] => []
  | s :: _ => familyAt s.target s.property

theorem family_path_only {s t : Statement} {xs ys : List Statement}
    (sameTarget : s.target = t.target) (sameKey : s.property = t.property) :
    familyWithGlobals (s :: xs) = familyWithGlobals (t :: ys) := by
  rw [familyWithGlobals,familyWithGlobals,sameTarget,sameKey]

theorem metadata_table {root key : String} {n : Nat}
    (signature : intrinsicArity root = some n) (kind : key = "name" ∨ key = "length") :
    familyAt [root] key = [⟨[],root,root,n⟩] := by
  rw [familyAt,ite_eq_left kind,intrinsicAt,signature]

theorem binding_table {root key : String} {n : Nat}
    (receiver : root = "this" ∨ root = "globalThis")
    (binding : ¬ (key = "name" ∨ key = "length"))
    (signature : intrinsicArity key = some n) :
    familyAt [root] key = [⟨[root],key,key,n⟩] := by
  rw [familyAt,ite_eq_right binding,ite_eq_left receiver,intrinsicAt,signature]

theorem nested_methods (root x key : String) (rest : List String) :
    familyAt (root :: x :: rest) key = standard root := rfl

theorem direct_methods {root key : String}
    (owner : ¬ (root = "this" ∨ root = "globalThis"))
    (ordinary : ¬ (key = "name" ∨ key = "length")) :
    familyAt [root] key = standard root := by
  rw [familyAt,ite_eq_right ordinary,ite_eq_right owner]

end JsProof.Test262.Properties
