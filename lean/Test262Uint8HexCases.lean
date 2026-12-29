import Test262Uint8HexRun
import Test262Uint8StoreParse

/-!
Read tables, independent examples, report checks and a subarray whose backing array is observed separately. The type of each claim fixes which observations must be present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Hex
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)

open JsProof.Test262.Uint8Store.Read
namespace Read

def first : Parts := [.word "pair",.lb,.number 0,.rb]
def second : Parts := [.word "pair",.lb,.number 1,.rb]
def len : Parts := [.dot,.word "length"]
def label : Parts := [.comma,str "decoding ",.plus] ++ first ++ [.rp,.semi]

def fromCall : Parts := [.word "Uint8Array",.dot,.word "fromHex",.lp]
def setCall (name : String) : Parts := [.word name,.dot,.word "setFromHex",.lp]

def factory (rows : List (Text × List Nat)) : Parser Program := fun ts => do
  let args := [.word "arr",.comma] ++ second
  let tail ← take (Uint8Store.Read.bind "arr" ++ fromCall ++ first ++ [.rp,.semi] ++
    same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "arr",.rp,
      .comma,.word "Uint8Array",.dot,.word "prototype"] ++ label ++
    same ++ [.word "arr"] ++ len ++ [.comma] ++ second ++ len ++ label ++
    same ++ [.word "arr",.dot,.word "buffer",.dot,.word "byteLength",.comma] ++
      second ++ len ++ label ++ Uint8Store.Read.compare ++ args ++ label ++ close) ts
  return (rows.map (fun item => ⟨.fromHex item.1,.fresh item.2⟩),tail)

def into (rows : List (Text × List Nat)) : Parser Program := fun ts => do
  let (init,t) ← vector (← take (Uint8Store.Read.bind "allFF") ts)
  let t ← take ([.semi] ++ Uint8Store.Read.bind "target" ++ allocate ++ [.word "allFF",.rp,.semi] ++
    Uint8Store.Read.bind "result" ++ setCall "target" ++ first ++ [.rp,.semi] ++
    same ++ [.word "result",.dot,.word "read",.comma] ++ first ++ len ++ [.rp,.semi] ++
    same ++ [.word "result",.dot,.word "written",.comma] ++ second ++ len ++ [.rp,.semi] ++
    Uint8Store.Read.bind "expected" ++ second ++ [.dot,.word "concat",.lp,.word "allFF",.dot,
      .word "slice",.lp] ++ second ++ len ++ [.rp,.rp]) t
  let t ← take (Uint8Store.Read.compare ++ [.word "target",.comma,.word "expected"] ++ label ++ close)
    (← endStmt t)
  return (rows.map (fun (s,xs) => ⟨.setFromHex (.full init) s,
    .result ⟨s.length,xs.length⟩ (xs ++ init.drop xs.length) none⟩),t)

def table : Parser Program := fun ts => do
  let (rows,t) ← array pair (← take (Uint8Store.Read.bind "cases") ts)
  guard (!rows.isEmpty)
  let t ← take (loop "cases" "pair") t
  factory rows t <|> into rows t

def setRead (name : String) : Parser (Text × Report) := fun ts => do
  let (s,t) ← text (← take (Uint8Store.Read.bind "result" ++ setCall name) ts)
  let (report,t) ← counts (← take [.rp,.semi] t)
  return ((s,report),t)

def target : Parser (Probe Request) := fun ts => do
  let (data,t) ← newTarget "target" ts
  let ((s,report),t) ← setRead "target" t
  let (view,t) ← expected "target" t
  return (⟨.setFromHex (.full data) s,.result report view none⟩,t)

def sectionView (data : List Nat) (a z : Nat) :=
  Target.mk (data.take a) ((data.drop a).take (z-a)) (data.drop z)

theorem sectionView_exact {data : List Nat} (low : a ≤ z) (high : z ≤ data.length) :
    (sectionView data a z).bytes = data ∧ (sectionView data a z).before.length = a ∧
    (sectionView data a z).view.length = z-a := by
  have start := Nat.le_trans low high
  rw [sectionView,Target.bytes]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have rest := List.take_append_drop (z-a) (data.drop a)
    rw [List.drop_drop,Nat.add_sub_of_le low] at rest
    rw [rest,List.take_append_drop]
  · rw [List.length_take,Nat.min_eq_left start]
  · rw [List.length_take,List.length_drop,Nat.min_eq_left (Nat.sub_le_sub_right high a)]

def subarray : Parser (Probe Request) := fun ts => do
  let (data,t) ← newTarget "base" ts
  let (a,t) ← number (← take (Uint8Store.Read.bind "subarray" ++ [.word "base",.dot,.word "subarray",.lp]) t)
  let (z,t) ← number (← take [.comma] t)
  guard (a ≤ z && z ≤ data.length)
  let ((s,report),t) ← setRead "subarray" (← take [.rp,.semi] t)
  let (view,t) ← expected "subarray" t
  let (backing,t) ← expected "base" t
  let b := sectionView data a z
  return (⟨.setFromHex b s,.result report view (some backing)⟩,t)

def encode : Parser (Probe Request) := fun ts => do
  let (data,t) ← vector (← take (same ++ [.lp] ++ allocate) ts)
  let (out,t) ← text (← take [.rp,.rp,.dot,.word "toHex",.lp,.rp,.comma] t)
  return (⟨.toHex (.full data),.text out⟩,← take [.rp,.semi] t)

end Read

end JsProof.Test262.Uint8Hex
