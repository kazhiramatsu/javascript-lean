import Test262ForOfResizeLex

/-!
View offsets are expressed in elements. Resize targets are byte
sizes and are scaled only where requested by the source. The expected
iteration list is read independently of the view, either as a dense
literal or as two fixed loops that append numbers and optional zeros.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)

def names : List String :=
  ["ta","ta1","ta2","ta_with_offset","ta_with_offset1","ta_with_offset2",
   "empty_ta","empty_ta_with_offset","length_tracking_ta",
   "length_tracking_ta_with_offset","length_tracking_ta_with_offset2",
   "empty_length_tracking_ta_with_offset"]

def reset (first : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← if first then take [.word "let"] ts else some ts
  take [.word "rab",.eq,.word "CreateRab",.lp,.word "buffer_byte_length",
    .comma,.word "ctor",.rp,.semi] ts

def offset : Reader Nat
  | ⟨.number 0,_⟩ :: ts => some (0,ts)
  | ⟨.word "byte_offset",_⟩ :: ts => some (2,ts)
  | ⟨.word "buffer_byte_length",_⟩ :: ts => some (10,ts)
  | _ => none

def view (ts : Tokens) : Option (String × Nat × Option Nat × Tokens) := do
  let ⟨.word name,_⟩ :: ts ← take [.word "const"] ts | none
  guard (names.contains name)
  let ts ← take [.eq,.word "new",.word "ctor",.lp,.word "rab"] ts
  let (off,ts) ← match take [.comma] ts with
    | none => some (0,ts)
    | some more => offset more
  let (fixed,ts) ← match take [.comma] ts with
    | none => some (none,ts)
    | some more => do
      let (n,ts) ← smallNumber more
      pure (some n,ts)
  pure (name,off,fixed,← take [.rp,.semi] ts)

def listTail : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← smallNumber ts
    match take [.comma] ts with
    | none => pure ([x],← take [.rb] ts)
    | some more => do
      let (xs,ts) ← listTail n more
      pure (x::xs,ts)

def literal (ts : Tokens) : Option (List Nat × Tokens) := do
  let ts ← take [.lb] ts
  match take [.rb] ts with
  | some more => some ([],more)
  | none => listTail 20 ts

def pushLoop (start value : List Lexeme) :=
  take ([.word "for",.lp,.word "let",.word "i",.eq] ++ start ++ [.semi,.word "i",
    .word "<",.word "no_elements",.semi,.increment,.word "i",.rp,.lc,
    .word "expected",.dot,.word "push",.lp] ++ value ++ [.rp,.semi,.rc])

def expectedLoop (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (i%128) :: expectedLoop (i+1) n

def expected (ts : Tokens) : Option (List Nat × Tokens) := do
  let ts ← take [.lc,.word "let",.word "expected",.eq,.lb,.rb,.semi] ts
  let lhs : List Lexeme := [.word "i",.word "%",.number 128]
  let (start,ts) ← match pushLoop [.number 0] lhs ts with
    | some more => some (0,more)
    | none => do pure (2,← pushLoop [.word "offset"] lhs ts)
  let first := expectedLoop start (10-start)
  match pushLoop [.number 0] [.number 0] ts with
  | some more => some (first ++ List.replicate 10 0,more)
  | none => some (first,ts)

def timing : Reader Nat
  | ⟨.word "no_elements",_⟩ :: ⟨.minus,_⟩ :: ⟨.word "offset",_⟩ :: ts => some (10-2,ts)
  | ⟨.word "no_elements",_⟩ :: ts => some (10,ts)
  | ts => smallNumber ts

def extent : Reader Extent
  | ⟨.word "buffer_byte_length",_⟩ :: ⟨.star,_⟩ :: ⟨.number 2,_⟩ :: ts => some (.twice,ts)
  | ⟨.word "buffer_byte_length",_⟩ :: ⟨.word "/",_⟩ :: ⟨.number 2,_⟩ :: ts =>
    some (.half,ts)
  | ⟨.word "byte_offset",_⟩ :: ⟨.word "/",_⟩ :: ⟨.number 2,_⟩ :: ts => some (.halfOffset,ts)
  | ⟨.word "byte_offset",_⟩ :: ts => some (.offset,ts)
  | ts => do
    let (n,ts) ← smallNumber ts
    pure (.bytes n,ts)

end JsProof.Test262.ForOf.Resize
