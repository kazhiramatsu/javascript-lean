import ObjectRegExpDirectionalExec
import Test262RegExpContextSyntax

/-! Capture indices always follow source order. They are allocated on
entry to a group. Assertions can be nested in either direction and
cannot themselves be followed by a quantifier in this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace JsProof.Test262.RegExpDirectional
open Objects
open Objects.RegExpDirections (Term Rule Dir)
open Values (Text Datum)


open RegExpSyntax (Chars Reader limits)
inductive Group where
  | capture (i : Nat)
  | plain
  | look (way : Dir) (yes : Bool)

def group (n : Nat) : Chars → Option (Group × Nat × Chars)
  | '?' :: '<' :: '=' :: xs => some (.look .backward true,n,xs)
  | '?' :: '<' :: '!' :: xs => some (.look .backward false,n,xs)
  | '?' :: '=' :: xs => some (.look .forward true,n,xs)
  | '?' :: '!' :: xs => some (.look .forward false,n,xs)
  | '?' :: ':' :: xs => some (.plain,n,xs)
  | '?' :: _ => none
  | xs => some (.capture (n+1),n+1,xs)

def quantified (q : Term) (lo : Nat) (hi : Option Nat) : Chars → Term × Chars
  | '?' :: xs => (.times lo hi false q,xs)
  | xs => (.times lo hi true q,xs)

def quantify (q : Term) : Reader Term
  | '?' :: xs => some (quantified q 0 (some 1) xs)
  | '*' :: xs => some (quantified q 0 none xs)
  | '+' :: xs => some (quantified q 1 none xs)
  | '{' :: xs => do
    let ((lo,hi),tail) ← limits xs
    return quantified q lo hi tail
  | xs => some (q,xs)

def Group.wrap (g : Group) (q : Term) (xs : Chars) : Option (Term × Chars) :=
  match g with
  | .capture i => quantify (.group i q) xs
  | .plain => quantify q xs
  | .look way yes => some (.look way yes q,xs)

def atom : Reader Term
  | ts => do
    let (a,t) ← RegExpContext.Syntax.atom ts
    match a with
    | .basic (.one c) => return (.one c,t)
    | .dot => return (.dot,t)
    | .back i => return (.back i,t)
    | _ => none

def join (p q : Term) : Term := match p with
  | .empty => q
  | _ => .seq p q

end JsProof.Test262.RegExpDirectional
