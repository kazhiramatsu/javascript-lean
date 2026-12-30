import Test262HarnessDeepCache

/-!
Only failed comparisons format diagnostics. The supported error inputs have no repeated reference within either side, no nontrivial key escaping and no boxed diagnostic. Reject other branches instead of inferring successful formatting. Matching cyclic objects bypass formatting entirely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def simple : Datum → Option Text
  | .number n =>
    if n = .posZero then some [48] else
    if n = .ofNat 1 then some [49] else
    if n = .ofNat 2 then some [50] else none
  | .big n => if n = 1 then some [49,110] else if n = 2 then some [50,110] else none
  | .flag b => some (ascii (if b then "true" else "false"))
  | .null => some (ascii "null")
  | .undef => some (ascii "undefined")
  | .text txt => do
    guard (txt.all (fun u => decide (32 ≤ u ∧ u < 127 ∧ u ≠ 34 ∧ u ≠ 92)))
    pure ([34] ++ txt ++ [34])

abbrev Seen := List V
abbrev Printed := Option (Text × Seen)
abbrev Formatter := Seen → V → Printed

def mark (seen : Seen) (v : V) : Option Seen := do
  guard (!seen.any (HarnessSelf.equal v))
  pure (v::seen)

inductive Piece where
  | item (v : V)
  | field (k : Nat) (v : V)
  | binding (k v : V)

def piece (render : Formatter) (seen : Seen) : Piece → Printed
  | .item v => render seen v
  | .field k v => do
    guard (97 ≤ k ∧ k ≤ 122)
    let (value,t) ← render seen v
    pure ([k,58,32] ++ value,t)
  | .binding k v => do
    let (name,t) ← render seen k
    let (value,u) ← render t v
    pure (name ++ ascii " => " ++ value,u)

def joinPieces (render : Formatter) : Seen → List Piece → Printed
  | seen,[] => some ([],seen)
  | seen,x::xs => do
    let (label,t) ← piece render seen x
    let (rest,u) ← joinPieces render t xs
    pure (label ++ (if xs.isEmpty then [] else [44,32]) ++ rest,u)

def fieldPieces (s : Store) (i : Nat) : List Nat → Option (List Piece)
  | [] => some []
  | k::ks => do
    let v ← read s i (.string [k])
    pure (.field k v :: (← fieldPieces s i ks))

def renderObject (s : Store) (i : Nat) (render : Formatter) (seen : Seen) : Slot → Printed
  | .ordinary => do
    let keys ← names s i
    let xs ← fieldPieces s i keys
    let (text,t) ← joinPieces render seen xs
    pure (ascii "Object {" ++ text ++ [125],t)
  | .array n => do
    let xs ← elements s i n
    let (text,t) ← joinPieces render seen (xs.map Piece.item)
    pure ([91] ++ text ++ [93],t)
  | .collection paired xs => do
    let items ← iterator s i xs
    let (text,t) ← joinPieces render seen
      (items.map (fun e => if paired then .binding e.key e.value else .item e.key))
    pure (ascii (if paired then "Map {" else "Set {") ++ text ++ [125],t)
  | .wrapper _ => none

def format (s : Store) : Nat → Formatter
  | 0,_,_ => none
  | _+1,seen,.primitive v => do pure (← simple v,seen)
  | _+1,seen,.symbol i => do pure (ascii "Symbol()",← mark seen (.symbol i))
  | n+1,seen,.object i => do
    let t ← mark seen (.object i)
    renderObject s i (format s n) t (← slot s i)

def failure (s : Store) (x y : V) : Option Text := do
  let (a,_) ← format s 16 [] x
  let (b,_) ← format s 16 [] y
  let msg := ascii "Expected " ++ a ++ ascii " to be structurally equal to " ++ b ++ [46,32]
  guard (msg.length ≤ 65535)
  pure msg

theorem diagnostic {s x y msg} (ok : failure s x y = some msg) :
    ∃ a t b u, format s 16 [] x = some (a,t) ∧ format s 16 [] y = some (b,u) ∧
      msg = ascii "Expected " ++ a ++ ascii " to be structurally equal to " ++ b ++ [46,32] ∧
      msg.length ≤ 65535 := by
  obtain ⟨⟨a,t⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,short,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨a,t,b,u,left,right,rfl,gate.mp short⟩

end JsProof.Test262.HarnessDeep
