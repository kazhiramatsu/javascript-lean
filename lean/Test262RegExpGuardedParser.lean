import Test262RegExpGuardedStatement

/-! Large repeat bounds are parsed as exact naturals. No expansion,
small integer wrapping or control-dependent matching occurs here.
Only a closed and unescaped subgrammar with no flags is recognized. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)

abbrev Chars := List Char

def digits (cs : Chars) : Option (Nat × Chars) := do
  let ds := cs.takeWhile digit
  guard (!ds.isEmpty && ds.length ≤ 16)
  let n : Nat := ds.foldl (fun a c => 10*a + (c.toNat - 48)) 0
  guard (n ≤ 9007199254740991)
  return (n,cs.dropWhile digit)

def quantifier : Chars → Option (Bounds × Chars)
  | '{' :: cs => do
    let (lo,rest) ← digits cs
    match rest with
    | '}' :: tail => return (⟨lo,some lo⟩,tail)
    | ',' :: '}' :: tail => return (⟨lo,none⟩,tail)
    | ',' :: more =>
      let (hi,'}' :: tail) ← digits more | none
      guard (lo ≤ hi)
      return (⟨lo,some hi⟩,tail)
    | _ => none
  | _ => none

def body (raw : String) : Option Chars := do
  let '/' :: rest := bytes raw | none
  let '/' :: cs := rest.reverse | none
  return cs.reverse

def finish (kind : Use) (source token : Chars) (s : Text) : Option Probe := do
  let (n,tail) ← quantifier token
  guard (tail.all (fun c => alpha c || digit c))
  return ⟨kind,source.map Char.toNat,n,tail.map Char.toNat,s⟩

def tested (raw : String) (s : Text) : Option Probe := do
  let b ← body raw
  let c :: cs := b | none
  guard (alpha c)
  finish (.testing c.toNat) b cs s

def direct (raw : String) (s : Text) : Option Probe := do
  let b ← body raw
  let '.' :: cs := b | none
  finish .direct b cs s

def printed (raw : String) (s : Text) : Option Probe := do
  let b ← body raw
  let '(' :: '?' :: ':' :: '(' :: '?' :: '=' :: c :: ')' :: ')' :: '.' :: cs := b | none
  guard (alpha c)
  finish (.print c.toNat) b cs s

end JsProof.Test262.RegExpGuarded
