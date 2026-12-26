import TestNegativeScopeGrammar
import TestNegativeClasses

/-!
Project lexical scope and restricted productions, starting at the beginning
of the supplied Script. Only a positive combination of tokens gives a claim.
No search occurs inside arbitrary comments, literals or unparsed statements.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Scopes

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

abbrev Raw := List Char

def punct (p : String) (xs : Raw) : Option Raw := Header.takeText p (Header.trim xs)

def ident (xs : Raw) : Option (Names.Spelled × Raw) := do
  let c :: cs := Header.trim xs | none
  let (w, more) ← Names.readName c cs
  if let b :: _ := more.rest then guard (b.toNat < 128)
  return (w, more.rest)

def keyword (name : String) (xs : Raw) : Option Raw := do
  let (w, rest) ← ident xs
  guard (w.raw name)
  return rest

def privateName (xs : Raw) : Option (String × Raw) := do
  let rest ← punct "#" xs
  let (w, tail) ← ident rest
  return (w.text, tail)

def digit (xs : Raw) : Option Raw := do
  let c :: cs := Header.trim xs | none
  guard ('0' ≤ c && c ≤ '9')
  return cs

def number (xs : Raw) : Option Raw := do
  let rest ← digit xs
  match rest with
  | c :: cs => if '0' ≤ c && c ≤ '9' then some cs else some rest
  | [] => some []

def emptyParams (xs : Raw) : Option Raw := do punct ")" (← punct "(" xs)

def emptyBody (xs : Raw) : Option Raw := do punct "}" (← punct "{" xs)

def bodyStart (xs : Raw) : Option Raw := do punct "{" (← emptyParams xs)

private def line : Raw → Bool
  | [] => false
  | c :: cs => Header.separator c cs || line cs

/-- A multi-line comment can contain a line terminator. Test only the bytes
    consumed as trivia, preserving the gap before the next token. -/
def lineBreak (xs : Raw) : Bool :=
  line (xs.take (xs.length - (Header.trim xs).length))

private def counter (cs : Raw) : Option Raw := do
  let (_, xs) ← ident (← keyword "var" cs)
  punct ";" (← number (← punct "=" xs))

private def enclosingFunction (cs : Raw) : Option Raw := do
  let head := (keyword "async" cs).getD cs
  let tail ← keyword "function" head
  let (_, more) ← ident ((punct "*" tail).getD tail)
  bodyStart more

private def assigned (cs : Raw) : Option Raw := do
  let (_, xs) ← ident (← keyword "var" cs)
  punct "=" xs

/-- Recognized contexts are top-level declarations and expressions and the
    first class in a top-level function. None has an outer private scope. -/
def classHead (cs : Raw) : Option Raw := do
  let initial := (counter cs).getD cs
  let top := (enclosingFunction initial).getD initial
  let start := (assigned top <|> (do punct "," (← digit top))).getD top
  let name ← keyword "class" start
  match ident name with
  | some (w, rest) => if w.raw "extends" then some name else some rest
  | none => some name

def firstElement (cs : Raw) : Option Raw := do
  let head ← classHead cs
  if let some ext := keyword "extends" head then
    let (base, rest) ← ident ext
    guard (!Names.reserved base.text)
    punct "{" rest
  else punct "{" head

private def classDeclaration (cs : Raw) : Option (String × Raw) := do
  let (name, tail) ← ident (← keyword "class" cs)
  return (name.text, ← emptyBody tail)

def duplicateClasses (cs : Raw) : Option Claim := do
  let (scope, top) := match punct "{" cs with
    | some block => (Scope.block, block)
    | _ => (.script, cs)
  let (x, tail) ← classDeclaration top
  let (y, _) ← classDeclaration ((punct ";" tail).getD tail)
  return .distinct scope x y

private def bodyOfChain (parent : List Layer) (ts : Classes.Tokens) :
    Option (List Layer × Classes.Tokens) := do
  let .mark '{' :: xs := ts | none
  let (body, rest) ← Classes.classBody (!parent.isEmpty) 10 xs
  return (Layer.ofClass body :: parent, rest)

/-- Each link extends the previous class expression directly. The chain is
    closed at the last brace before its private environments are checked. -/
def chain : Nat → Classes.Tokens → Option (List Layer × Classes.Tokens)
  | 0, _ => none
  | n + 1, .word kw _ :: ts => do
    guard (kw.raw "class")
    let tail := match ts with
      | .word w _ :: xs => if w.raw "extends" then ts else xs
      | _ => ts
    match tail with
    | .word ext _ :: rest =>
      guard (ext.raw "extends")
      let (parent, body) ← chain n rest
      bodyOfChain parent body
    | _ => bodyOfChain [] tail
  | _, _ => none

private def classChain (cs : Raw) : Option Claim := do
  let ts ← Classes.scan 100 cs
  let (layers, rest) ← chain 8 ts
  let (allLayers, tail) ← bodyOfChain layers rest
  let done : Bool := match tail with | [] | [.mark ';'] => true | _ => false
  guard done
  return .privateScope allLayers

private def directArrow (cs : Raw) : Option Claim := do
  let start := (keyword "async" cs).getD cs
  if let some (_, lhs) := ident start then
    if (punct "=>" lhs).isSome then return .heritage .bareArrow
  let params ← punct "(" start
  let rest := match ident params with
    | some (_, xs) => xs
    | none => params
  let _ ← punct "=>" (← punct ")" rest)
  return .heritage .bareArrow

private def memberName (cs : Raw) : Option String := do
  let (_, rest) ← ident cs
  let (name, tail) ← privateName (← punct "." rest)
  let _ ← punct ";" tail
  return name

private def freeFunction (cs : Raw) : Option Claim := do
  let body ← bodyStart (← keyword "function" cs)
  let (_, xs) ← ident body
  let name ← memberName (← punct "=" xs)
  return .privateScope [⟨[], [name]⟩]

private def strictWith (cs : Raw) : Option Claim := do
  let (_, xs) ← ident (← keyword "function" (← punct "(" cs))
  let _ ← punct "(" (← keyword "with" (← bodyStart xs))
  return .statement .function true .withObject

def heritage (cs : Raw) : Option Claim := do
  let parent ← keyword "extends" (← classHead cs)
  directArrow parent <|> strictWith parent <|> freeFunction parent <|> classChain parent

def exterior (cs : Raw) : Option Claim := do
  let body ← enclosingFunction cs <|> (do
    let (_, more) ← ident cs
    punct ";" (← emptyBody (← punct "=" more)))
  let name ← memberName body
  return .privateScope [⟨[], [name]⟩]

/-- The label environment is empty at the start of a static initializer.
    A line terminator after break or continue detaches a following name. -/
private def staticFacts : Classes.Tokens → Option Claim
  | .word first _ :: .word x _ :: .mark ';' :: .word second _ :: .word y _ :: .mark ';' :: _ => do
    guard (first.raw "let")
    if second.raw "let" then some (.distinct .lexical x.text y.text)
    else if second.raw "var" then some (.distinct .lexicalVar x.text y.text)
    else none
  | .word x _ :: .mark ':' :: .word y _ :: .mark ':' :: _ =>
    some (.distinct .labels x.text y.text)
  | .word x _ :: .mark ':' :: .word loop _ :: .mark '(' :: .word _ _ :: .mark ')' ::
      .mark '{' :: .word jump true :: .word y _ :: .mark ';' :: _ => do
    guard (loop.raw "while" && (jump.raw "break" || jump.raw "continue"))
    return .jump y.text [x.text]
  | .word kw _ :: .digit :: .mark ';' :: _ => do
    guard (kw.raw "await")
    return .statement .staticBlock true .awaiting
  | .word kw _ :: .mark ';' :: _ =>
    if kw.raw "return" then some (.statement .staticBlock true .returning)
    else if kw.raw "yield" then some (.identifier ⟨.reference, kw⟩)
    else none
  | .word kw _ :: .word name _ :: .mark '{' :: _
  | .mark '(' :: .word kw _ :: .word name _ :: .mark '{' :: _ => do
    guard (kw.raw "class")
    return .staticName name.text
  | .mark '(' :: .word kw _ :: .mark '{' :: .mark '[' :: .word w _ :: .mark ']' ::
      .mark '(' :: .mark ')' :: .mark '{' :: _ => do
    guard (kw.raw "class")
    return .computed (.identifier w.text)
  | _ => none

def staticBlock (cs : Raw) : Option Claim := do
  let inside ← punct "{" (← keyword "static" (← firstElement cs))
  staticFacts (← Classes.scan 50 inside)

end JsProof.Test262.Negative.Scopes
