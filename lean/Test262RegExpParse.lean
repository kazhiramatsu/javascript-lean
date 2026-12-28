import Test262RegExpClasses

/-! Parse alternatives left to right, with numbered captures assigned
on entry to each capturing group. Quantifiers attach to exactly one
atom or group, carry greediness, and never silently consume an anchor.
Unknown flags or pattern grammar return none. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.RegExpSyntax
open Objects.RegExpCore (Code Pattern)
open Values (Text)

def natural (cs : Chars) : Option (Nat × Chars) := do
  let ds := cs.takeWhile digit
  guard (!ds.isEmpty)
  let n : Nat := ds.foldl (fun (n : Nat) d => n*10 + (d.toNat - 48)) 0
  guard (n ≤ 128)
  return (n,cs.dropWhile digit)

def limits (cs : Chars) : Option ((Nat × Option Nat) × Chars) := do
  let (lo,xs) ← natural cs
  match xs with
  | '}' :: rest => return ((lo,some lo),rest)
  | ',' :: '}' :: rest => return ((lo,none),rest)
  | ',' :: xs =>
    let (hi,'}' :: rest) ← natural xs | none
    guard (lo ≤ hi)
    return ((lo,some hi),rest)
  | _ => none

def quantified (p : Pattern) (lo : Nat) (hi : Option Nat) : Chars → Pattern × Chars
  | '?' :: xs => (.times lo hi false p,xs)
  | xs => (.times lo hi true p,xs)

def quantify (p : Pattern) : Reader Pattern
  | '?' :: xs => some (quantified p 0 (some 1) xs)
  | '*' :: xs => some (quantified p 0 none xs)
  | '+' :: xs => some (quantified p 1 none xs)
  | '{' :: xs => do
    let ((lo,hi),tail) ← limits xs
    return quantified p lo hi tail
  | xs => some (p,xs)

def join (p q : Pattern) := match p with
  | .empty => q
  | _ => .seq p q

def group (n : Nat) : Chars → Option (Bool × Nat × Chars)
  | '?' :: ':' :: xs => some (false,n,xs)
  | '?' :: _ => none
  | xs => some (true,n+1,xs)

def expression (dotAll : Bool) :
    Nat → Pattern → Nat → Chars → Option (Pattern × Nat × Chars)
  | _,p,n,[] => some (p,n,[])
  | _,p,n,')' :: xs => some (p,n,')' :: xs)
  | fuel+1,p,n,'|' :: xs => do
    let (q,count,tail) ← expression dotAll fuel .empty n xs
    return (.alt p q,count,tail)
  | fuel+1,p,n,'(' :: xs => do
    let (capture,index,xs) ← group n xs
    let (q,count,')' :: tail) ← expression dotAll fuel .empty index xs | none
    let (part,rest) ← quantify (if capture then .group index q else q) tail
    expression dotAll fuel (join p part) count rest
  | fuel+1,p,n,'^' :: tail => expression dotAll fuel (join p (.position false)) n tail
  | fuel+1,p,n,'$' :: tail => expression dotAll fuel (join p (.position true)) n tail
  | fuel+1,p,n,cs => do
    let (q,xs) ← atom dotAll cs
    let (part,rest) ← quantify q xs
    expression dotAll fuel (join p part) n rest
  | _,_,_,_ => none

structure Literal where
  code : Code
  flags : Text
  deriving Lean.ToExpr

def flags : Chars → Bool
  | [] => true
  | c :: cs => (bytes "giys").contains c && !cs.contains c && flags cs

def literal (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: suffix := xs.dropWhile (fun c => c != '/') | none
  guard (flags suffix && !body.isEmpty && body.length ≤ 512)
  let (pattern,count,[]) ← expression (suffix.contains 's') body.length .empty 0 body | none
  guard (count = pattern.slots.length)
  return ⟨⟨pattern,count,suffix.contains 'g',suffix.contains 'y',suffix.contains 'i'⟩,
    suffix.map Char.toNat⟩

theorem duplicates (c : Char) (rest : Chars) (found : rest.contains c = true) :
    flags (c :: rest) = false := by rw [flags,found];simp only [Bool.not_true,Bool.and_false,Bool.false_and]

theorem no_unicode (xs : Chars) : flags ('u' :: xs) = false ∧ flags ('v' :: xs) = false := ⟨rfl,rfl⟩

end JsProof.Test262.RegExpSyntax
