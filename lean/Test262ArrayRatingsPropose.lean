import Test262ArrayRatingsSource

/-!
Source compression proposes a candidate only. The certified term's
rendered bytes must equal the file, independently checked at proposal
and by the harness using the exact term in the theorem.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

namespace Propose

def numerical (d : Char) : Option Nat := do
  guard (decide (48 ≤ d.toNat ∧ d.toNat ≤ 57))
  return d.toNat-48

def suffix : List Char → Option (Width × Nat)
  | [] => some (.one,0)
  | [x,y] => do return (.pair, (← numerical x)*10 + (← numerical y))
  | [x,y,z] => do return (.triple,(← numerical x)*100 + (← numerical y)*10 + (← numerical z))
  | _ => none

def strip : List Char → List Char → Option (List Char)
  | [],rest => some rest
  | _::_,[] => none
  | a::as,b::bs => if a = b then strip as bs else none

def grade (cs : List Char) : Option Grade :=
  if cs = bytes ", rating: 2 }," then some .two
  else if cs = bytes ", rating: 3 }," then some .three
  else if cs = bytes ", rating: 4 }," then some .four
  else none

def stop (rev : List Char) : List Char → Option (List Char × Grade)
  | [] => none
  | '\''::tail => do return (rev.reverse,← grade tail)
  | c::cs => stop (c::rev) cs

def row (line : List Char) : Option Block := do
  let c::tail ← strip (bytes "  { name: '") line | none
  guard (decide (65 ≤ c.toNat ∧ c.toNat ≤ 90))
  let (digits,g) ← stop [] tail
  let (w,i) ← suffix digits
  return ⟨c.toNat,w,i,1,g⟩

def add (b : Block) : List Block → List Block
  | [] => [b]
  | a :: xs =>
    if a.grade = b.grade ∧ a.width = b.width ∧ a.nameHead = b.nameHead ∧
        a.start + a.count = b.start then
      {a with count:=a.count+1}::xs
    else b::a::xs

def collect (acc : List Block) (rev : List Char) : List Char → Option Source
  | [] => none
  | ']'::tail => if rev.isEmpty then some ⟨acc.reverse,String.ofList (']'::tail)⟩ else none
  | '\n'::rest => do
    let b ← row rev.reverse
    collect (add b acc) [] rest
  | c::rest => collect acc (c::rev) rest

def input (body : String) : Option Source := do
  let lines ← strip (bytes introText) (bytes body)
  let proposal ← collect [] [] lines
  guard (proposal.body == body)
  return proposal

end Propose
end JsProof.Test262.ArrayRatings
