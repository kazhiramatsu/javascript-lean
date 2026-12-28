import Test262RegExpSequenceRun
import Test262RegExpArrayTerms

/-! Only previously initialized string variables may occur in operands.
The regexp result, expected array and loop index are declared in a
fixed suffix, pairwise distinct from all source bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSequence
open TypedArrayBrands (Reader Tokens)

def fresh (seen : List String) (x : String) := Realm.scriptIdentifier x && !seen.contains x

def expr (seen : List String) : Reader Expr
  | .text s :: ts => some (.literal s,ts)
  | .word x :: ts => if seen.contains x then some (.name x,ts) else none
  | _ => none

def commands : Nat → List String → Tokens → Option (List Command × List String × Tokens)
  | n+1,seen,.word "var" :: .word x :: .gt :: a :: .semi :: ts => do
    guard (fresh seen x)
    let (v,[]) ← expr seen [a] | none
    let (cs,names,tail) ← commands n (x :: seen) ts
    return (.bind x v :: cs,names,tail)
  | n+1,seen,.word x :: .word "+=" :: a :: .semi :: ts => do
    guard (seen.contains x)
    let (v,[]) ← expr seen [a] | none
    let (cs,names,tail) ← commands n seen ts
    return (.update x v :: cs,names,tail)
  | _,seen,ts => some ([],seen,ts)

def items (seen : List String) : Nat → Reader (List Expr)
  | _,.rb :: ts => some ([],ts)
  | n+1,ts => do
    let (v,tail) ← expr seen ts
    match tail with
    | .rb :: rest => return ([v],rest)
    | .comma :: rest =>
      let (xs,tail) ← items seen n rest
      return (v :: xs,tail)
    | _ => none
  | 0,_ => none

def target (seen : List String) (name : String) (ts : Tokens) : Option (Target × Tokens) := do
  let (values,.semi :: .word a :: .dot :: .word "index" :: .gt :: .decimal pos :: .semi ::
      .word b :: .dot :: .word "input" :: .gt :: tail) ← items seen ts.length ts | none
  guard (a = name ∧ b = name ∧ pos ≤ Objects.ArraySearch.limit)
  let (v,.semi :: rest) ← expr seen tail | none
  return (⟨values,pos,v⟩,rest)

def suffix (seen : List String) (out desired : String) (ts : Tokens) : Option Names := do
  let n : RegExpArray.Parser.Names := ⟨none,out,desired,none⟩
  let ts ← RegExpArray.Parser.property n "length" ts
  let ts ← RegExpArray.Parser.property n "index" ts
  let .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .word right :: .dot :: .word "length" ::
      .semi :: .word incr :: .question :: .rp :: .lc :: rest ←
    RegExpArray.Parser.property n "input" ts | none
  guard (fresh (out :: desired :: seen) i)
  guard (i = test ∧ right = desired ∧ incr = i)
  let [] ← RegExpArray.Parser.body n i rest | none
  return ⟨out,desired,i⟩

end JsProof.Test262.RegExpSequence
