import Test262RangeSyntax

/-! The reader consumes the complete file and rejects lexical
redeclaration. Neither a catch-all prefix nor an unmatched closing
brace can provide a program. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.RangeScripts
namespace Parser

private def diagnostic : Reader Expr
  | .lp :: xs => do
    let (value,.rp :: tail) ← expr xs | none
    return (value,tail)
  | xs => expr xs

private def legacy (xs : Tokens) : Option (Statement × Tokens) := do
  let (a,.equal true true :: rest) ← expr xs | none
  let (b,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: more) ← expr rest | none
  if let .rp :: .semi :: .rc :: tail := more then return (.strict a b,tail)
  let .sign false :: extras := more | none
  let (_,.rp :: .semi :: .rc :: tail) ← diagnostic extras | none
  return (.strict a b,tail)

private def endTest : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (test,tail) ← expr xs
    return (.truth test,← endTest tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.invoke c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endTest tail)
  | .dot :: .word which :: .lp :: xs => do
    guard (which == "sameValue" || which == "notSameValue" || which == "compareArray")
    let (a,.comma :: tail) ← expr xs | none
    let (b,more) ← expr tail
    let statement := if which = "compareArray" then Statement.matches a b
      else Statement.same (which == "notSameValue") a b
    return (statement,← endTest more)
  | _ => none

private def setup : CallbackScripts.Statement → Bool
  | .uninitialized .. | .define .. | .setMethod .. | .setPrototype .. => true
  | _ => false

private def write (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,rest) ← term xs
  guard (SearchEffects.Parser.storage base)
  let (k,.gt :: tail) ← CallbackScripts.Parser.property rest | none
  let (v,.semi :: more) ← input tail | none
  return (.write base k v,more)

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "if" :: .lp :: xs => legacy xs
  | .word "delete" :: xs => do
    let (base,rest) ← term xs
    guard (SearchEffects.Parser.storage base)
    let (k,.semi :: tail) ← CallbackScripts.Parser.property rest | none
    return (.remove base k,tail)
  | .word decl :: .word id :: .gt :: xs => do
    guard ((decl == "var" || decl == "let") && localName id)
    let (value,.semi :: tail) ← expr xs | none
    let kind := if decl = "var" then Binding.declare else Binding.lexical
    return (.bind kind id value,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (value,.semi :: tail) ← expr xs | none
    return (.bind .update id value,tail)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word dst :: .gt ::
      .word "Array" :: .dot :: .word "prototype" :: .dot :: .word src :: .semi :: tail => do
    guard (dst = src)
    return (.borrowObject (← method src),tail)
  | .word id :: .dot :: .word dst :: .gt :: .word "Array" :: .dot ::
      .word "prototype" :: .dot :: .word src :: .semi :: tail => do
    guard (localName id && dst == src)
    return (.borrow id (← method src),tail)
  | xs => do
    if let some (s,tail) := CallbackScripts.Parser.statement xs then
      if setup s then return (.setup s,tail)
    if let some (.defined arg k hook config,.semi :: rest) := definition xs then
      return (.install arg k hook config,rest)
    if let some found := write xs then return found
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.invoke call,.semi :: tail) ← expr xs | none
    return (.skip call,tail)

def statements : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

end Parser

def declares : Statement → Option (String × Bool)
  | .bind .declare id _ | .setup (.uninitialized id) => some (id,false)
  | .bind .lexical id _ => some (id,true)
  | _ => none

def disjoint (seen : List (String × Bool)) : List Statement → Bool
  | [] => true
  | s :: rest =>
    match declares s with
    | none => disjoint seen rest
    | some (id,lexical) =>
      !seen.any (fun (prior,lex) => prior == id && (lex || lexical)) &&
        disjoint ((id,lexical) :: seen) rest

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.statements ts.length (EditScripts.Parser.kinds ts)
  if disjoint [] ss then some ss else none

theorem distinct_bindings {ts : Lex.Tokens} {ss : List Statement}
    (source : parse ts = some ss) : disjoint [] ss = true := by
  obtain ⟨_,_,done⟩ := Objects.Assign.bind_some_iff.mp source
  split at done
  · next valid => cases done; exact valid
  · cases done

end JsProof.Test262.RangeScripts
