import Test262ClassDynamicRead

/-!
CreateDynamicFunction with string arguments. The supported inner language
excludes comments, escaped names, parameter defaults, directives and
unresolved identifiers. Line terminators cannot join a restricted
production. Host permission to compile these strings is an explicit
assumption of this profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

namespace Inner
open GeneratorMeta.Read (take word finish)
open GeneratorMeta.Dynamic (tokenize partition parameters)

def supported (names : List String) :=
  names.all fun x => ["a","b","x","y","p","q"].contains x

def bound (names : List String) (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (names.contains x)
  return (x,t)

def continued (t : Tokens) : Option Tokens := do
  guard (!t.head?.any (fun token => token.line))
  return t

def returns (names : List String) (t : Tokens) : Option Body := do
  let (x,t) ← bound names (← continued (← take [.word "return"] t))
  if let some t := take [.plus] t then
    let (y,t) ← bound names t
    let [] ← finish t | none
    return .sum x y
  let (n,t) ← Read.number (← take [.star] t)
  let [] ← finish t | none
  return .times x n

def yields (names : List String) (t : Tokens) : Option Body := do
  let (x,t) ← bound names (← continued (← take [.word "yield"] t))
  let (y,t) ← bound names (← continued (← take [.semi,.word "yield"] t))
  let (n,t) ← Read.number (← take [.star] t)
  let [] ← finish t | none
  return .pair x y n

def body (family : Family) (names : List String) : Tokens → Option Body
  | [] | [⟨.semi,_⟩] => some .empty
  | t => returns names t <|> (if family = .generator then yields names t else none)

def parse (family : Family) (args : List Text) : Option Code := do
  let (p,b) := partition args
  let names ← parameters 8 (← tokenize p)
  guard (supported names)
  let result ← body family names (← tokenize b)
  return ⟨names,result⟩

def Parsed (family : Family) (args : List Text) (code : Code) :=
  ∃ pt bt, tokenize (partition args).1 = some pt ∧ tokenize (partition args).2 = some bt ∧
    parameters 8 pt = some code.parameters ∧ supported code.parameters = true ∧
    body family code.parameters bt = some code.body

theorem parse_iff {family : Family} {args : List Text} {code : Code} :
    parse family args = some code ↔ Parsed family args code := by
  constructor
  · intro ok
    obtain ⟨_,pt,ok⟩ := unpack ok
    obtain ⟨_,names,ok⟩ := unpack ok
    obtain ⟨_,safe,ok⟩ := unpack ok
    obtain ⟨_,bt,ok⟩ := unpack ok
    obtain ⟨_,body,done⟩ := unpack ok
    cases done
    exact ⟨_,_,pt,bt,names,guarded safe,body⟩
  · rintro ⟨_,_,pt,bt,names,safe,body⟩
    exact repack pt (repack names (repack (x := ()) (by rw [safe];rfl)
      (repack bt (repack body rfl))))
end Inner
end JsProof.Test262.ClassDynamic
