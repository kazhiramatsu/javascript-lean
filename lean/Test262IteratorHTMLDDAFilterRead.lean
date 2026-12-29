import Test262IteratorHTMLDDA

/-! A for-of loop consumes a filtered copy while shifting the original.
The second filter is stepped once and both result fields are observed.
All loop, array and result references must resolve to their declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorHTMLDDAFilter
open JsProof.Test262.Runtime (Tokens)
open IteratorHTMLDDA (Atom atom)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume lines)

structure Program where
  first : List Atom
  second : List Atom
  finished : Atom
  answer : Atom
  deriving Repr, Lean.ToExpr

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '.','.' :: '.' :: cs => some (.symbol (.word "..."),cs)
  | c,cs => IteratorHTMLDDA.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,t) ← piece line c cs
    return part.emit line (← scan n part.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported filter token"
  return ts

def items : Nat → Reader (List Atom)
  | _,.rb :: t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← atom [] t
    match t with
    | .comma :: t =>
      let (xs,rest) ← items n t
      return (a::xs,rest)
    | .rb :: t => return ([a],t)
    | _ => none

def declaration : Reader (String × List Atom)
  | .word "const" :: .word a :: .eq :: .lb :: t => do
    guard (IteratorHTMLDDA.identifier a)
    let (xs,.semi::t) ← items 10 t | none
    return ((a,xs),t)
  | _ => none

def filterCall (ts : Input) : Option Input := do
  let .word x :: .arrow :: .word y :: .rp :: t ←
    consume [.dot,.word "values",.lp,.rp,.dot,.word "filter",.lp] ts | none
  guard (IteratorHTMLDDA.identifier x && x == y)
  return t

def loop (a : String) (ts : Input) : Option Input := do
  let .word x :: t ← consume [.word "for",.lp,.word "const"] ts | none
  guard (IteratorHTMLDDA.identifier x && x != a)
  let t ← consume [.word "of",.lb,.word "...",.word a,.rb] t
  let t ← filterCall t
  let t ← consume [.rp,.lc] t
  let t ← IteratorEager.assertion t
  let t ← consume [.word a,.dot,.word "shift",.lp,.rp,.comma,.word x] t
  consume [.rc] (← PrototypeGlobals.finish t)

def observe (r k : String) (ts : Input) : Option (Atom × Input) := do
  let t ← IteratorEager.assertion ts
  let t ← consume [.word r,.dot,.word k,.comma] t
  let (a,t) ← atom [] t
  return (a,← PrototypeGlobals.finish t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let ((a,xs),t) ← declaration (ts.map Runtime.Token.lexeme)
  let t ← loop a t
  let ((b,ys),.word "const" :: .word r :: .eq :: .word name :: t) ← declaration t | none
  guard (name == b && IteratorHTMLDDA.identifier r && BoundInvocation.distinct [a,b,r])
  let t ← filterCall t
  let t ← consume [.dot,.word "next",.lp,.rp,.semi] t
  let (finished,t) ← observe r "done" t
  let (answer,[]) ← observe r "value" t | none
  return ⟨xs,ys,finished,answer⟩

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorHTMLDDAFilter
