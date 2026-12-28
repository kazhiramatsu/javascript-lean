import Test262RegExpPairEditionTerms

/-! An interior-cursor diagnostic starts with a fresh, stateful
Unicode dot literal. Names remain reserved across rows. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpPairEdition
abbrev lexAll := RegExpUnicodeScan.lexAll
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpParts.Parser (fixed)

def flags : List Char → Bool
  | [] => true
  | c :: cs => (bytes "guyvd").contains c && !cs.contains c && flags cs

def form : List Char → Option (Bool × List Char)
  | '/' :: '.' :: '/' :: fs => some (false,fs)
  | '/' :: '(' :: '.' :: ')' :: '/' :: fs => some (true,fs)
  | _ => none

def pattern (word : String) : Option (Bool × Values.Text) := do
  let (group,fs) ← form (bytes word)
  if flags fs && (fs.contains 'g' || fs.contains 'y') && (fs.contains 'u' != fs.contains 'v') then
    return (group,fs.map Char.toNat)
  else none

theorem stateful (ok : pattern word = some (group,fs)) :
    ∃ cs, form (bytes word) = some (group,cs) ∧ flags cs = true ∧
      (cs.contains 'g' || cs.contains 'y') = true ∧ (cs.contains 'u' != cs.contains 'v') = true ∧
      fs = cs.map Char.toNat := by
  unfold pattern at ok
  obtain ⟨⟨g,cs⟩,hit,done⟩ := Objects.Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next valid =>
    cases done
    obtain ⟨both,v⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨f,s⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨cs,hit,f,s,v,rfl⟩
  next => cases done

namespace Parser

def row (names : List String) : Reader (Row × List String)
  | .word "var" :: .word rx :: .gt :: .word pat :: .semi ::
      .word "var" :: .word subject :: .gt :: .text s :: .semi :: ts => do
    guard (fresh names rx && fresh (rx :: names) subject)
    let (group,fs) ← pattern pat
    let .word name :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: ts := ts | none
    guard (name = rx ∧ n ≤ Objects.ArraySearch.limit)
    let .word "var" :: .word out :: .gt :: .word ref :: .dot :: .word "exec" :: .lp ::
        .word arg :: .rp :: .semi :: ts := ts | none
    guard (fresh (subject :: rx :: names) out)
    guard (ref = rx ∧ arg = subject)
    let (g,ts) ← goal rx subject out s ts
    let (gs,tail) ← more rx subject out s ts.length ts
    return ((⟨⟨group,fs,s,n⟩,g :: gs⟩,out :: subject :: rx :: names),tail)
  | _ => none

def rows (names : List String) : Nat → Tokens → Option Program
  | _,[] => some []
  | fuel+1,ts => do
    let ((r,used),tail) ← row names ts
    return r :: (← rows used fuel tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let ((r,used),tail) ← row fixed ts
  return r :: (← rows used tail.length tail)

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPairEdition
