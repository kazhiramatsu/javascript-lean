
import Test262AsyncGenData
import Test262RuntimeLex

/- The Runtime lexer handles comments, ordinary literals and line flags.
   The one additional token is ... (encoded by .minus). Original minus
   spellings are not admitted. A line terminator before => is rejected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

private def tokenize : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | n+1, line, '.' :: '.' :: '.' :: cs => do
    return ⟨.minus,line⟩ :: (← tokenize n false cs)
  | _+1, _, '-' :: _ => none
  | n+1, line, c :: cs => do
    let (p,tail) ← Runtime.Lex.read false line c cs
    if let .symbol .arrow := p then guard (!line)
    let ts ← tokenize n p.after tail
    return p.emit line ts

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match tokenize (chars.length+1) false chars with
  | none => reject "syntax" "unsupported async loop token"
  | some ts => .ok ts

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | _, [] => none
  | k :: ks, t :: ts => if k = t.lexeme then take ks ts else none

def scalar : Reader Datum
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.str text,_⟩ :: ts => some (.text text,ts)
  | ⟨.number n,_⟩ :: ts => some (.number (Number.ofNat n),ts)
  | _ => none

-- Restrict names to avoid reserved syntax, helpers, built-ins, inherited
-- keys, the iterator/counter bindings and the special unresolved identifier.
def simple (name : String) : Bool :=
  identifier name && (bytes name).head?.any (fun c => ('a' ≤ c && c ≤ 'z') || c == '_') &&
  !["then","__proto__","toString","constructor","toLocaleString","valueOf",
    "isPrototypeOf","propertyIsEnumerable","hasOwnProperty","assert","async",
    "__defineGetter__","__defineSetter__","__lookupGetter__","__lookupSetter__",
    "iterCount","iter","asyncIter","fn","gen","promise","undefined","unresolvableReference",
    "print","globalThis","__consolePrintHandle__"].contains name

def distinct : List String → Bool
  | [] => true
  | n :: names => !names.contains n && distinct names

private def sequence (stop : Lexeme) (hole : Option α) (read : Reader α) :
    Nat → Reader (List α)
  | 0, _ => none
  | _+1, [] => none
  | n+1, t :: ts => do
    if t.lexeme = stop then return ([],ts)
    if t.lexeme = .comma then
      let x ← hole
      let (items,tail) ← sequence stop hole read n ts
      return (x :: items,tail)
    let (x,k :: rest) ← read (t :: ts) | none
    if k.lexeme = stop then return ([x],rest)
    guard (k.lexeme = .comma)
    let (items,tail) ← sequence stop hole read n rest
    return (x :: items,tail)

private def field (read : Reader Item) : Reader (String × Item)
  | ⟨.word name,_⟩ :: ⟨.colon,_⟩ :: ts => do
    guard (simple name)
    let (x,tail) ← read ts
    return ((name,x),tail)
  | _ => none

def literal : Nat → Reader Item
  | 0, _ => none
  | n+1, ⟨.lb,_⟩ :: ts => do
    let (items,rest) ← sequence .rb (some undefined) (literal n) (ts.length+1) ts
    return (.array items,rest)
  | n+1, ⟨.lc,_⟩ :: ts => do
    let (fields,rest) ← sequence .rc none (field (literal n)) (ts.length+1) ts
    guard (distinct (fields.map Prod.fst))
    return (.object fields,rest)
  | _+1, ts => do
    let (v,rest) ← scalar ts
    return (.scalar v,rest)

structure Target where
  pattern : Pattern
  names : List String

private def initializer (p : Target) : Reader Target
  | ⟨.eq,_⟩ :: ⟨.word "unresolvableReference",_⟩ :: ts =>
    some ({ p with pattern := .init p.pattern .unresolved },ts)
  | ⟨.eq,_⟩ :: ts => do
    let (x,tail) ← literal 32 ts
    return ({ p with pattern := .init p.pattern (.literal x) },tail)
  | ts => some (p,ts)

private def initialized (read : Reader Target) (ts : Tokens) : Option (Target × Tokens) := do
  let (p,tail) ← read ts
  initializer p tail

private def key (read : Reader Target) : Reader (String × Target)
  | ⟨.word name,_⟩ :: ⟨.colon,_⟩ :: ts => do
    guard (simple name)
    let (p,tail) ← initialized read ts
    return ((name,p),tail)
  | ⟨.word name,_⟩ :: ts => do
    guard (simple name)
    let (p,tail) ← initializer ⟨.assign name,[name]⟩ ts
    return ((name,p),tail)
  | _ => none

private inductive Piece where
  | skip
  | one (p : Target)
  | rest (p : Target)

private def elem (read : Reader Target) : Reader Piece
  | ⟨.minus,_⟩ :: ts => do
    let (p,rest) ← read ts
    guard (rest.head?.any (fun t => t.lexeme == .rb))
    return (.rest p,rest)
  | ts => do
    let (p,rest) ← initialized read ts
    return (.one p,rest)

private def assemble : List Piece → List (Option Pattern) × Option Pattern × List String
  | [] => ([],none,[])
  | .rest p :: _ => ([],some p.pattern,p.names)
  | .skip :: xs =>
    let (ys,tail,names) := assemble xs
    (none :: ys,tail,names)
  | .one p :: xs =>
    let (ys,tail,names) := assemble xs
    (some p.pattern :: ys,tail,p.names ++ names)

def pattern : Nat → Reader Target
  | 0, _ => none
  | _+1, ⟨.word name,_⟩ :: ts => do
    guard (simple name)
    return (⟨.assign name,[name]⟩,ts)
  | n+1, ⟨.lb,_⟩ :: ts => do
    let (pieces,rest) ← sequence .rb (some Piece.skip) (elem (pattern n)) (ts.length+1) ts
    let (entries,tail,names) := assemble pieces
    return (⟨.array entries tail,names⟩,rest)
  | n+1, ⟨.lc,_⟩ :: ts => do
    let (entries,rest) ← sequence .rc none (key (pattern n)) (ts.length+1) ts
    let bindings := entries.map (fun p => (p.1,p.2.pattern))
    let names := entries.flatMap (fun p => p.2.names)
    return (⟨.object bindings,names⟩,rest)
  | _+1, _ => none

end JsProof.Test262.AsyncGen
