import Test262BoundSurfaceTerm
import Test262Source

/-! Every event includes its complete assertion or side effect.
A lexical break after return prevents reading the following access
inside assert.throws. Only an exact TypeError guard is supported. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.BoundSurface
open BoundInvocation (Reader Input scalar identifier distinct safeReturn)
open JsProof.Test262.Runtime (Tokens)
open Assignments (ascii)
open Objects.BoundProperties (Restricted)

def endCall : Input → Option Input
  | [.rp] | [.comma,.str _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .str _ :: .rp :: .semi :: tail => some tail
  | _ => none

def restricted : String → Option Restricted
  | "caller" => some .caller
  | "arguments" => some .arguments
  | _ => none

def access : Reader Access
  | .semi :: rest => some (.read,rest)
  | .eq :: .lc :: .rc :: .semi :: rest => some (.writeObject,rest)
  | .eq :: xs => do
    let (d,.semi :: rest) ← scalar xs | none
    return (.write d,rest)
  | _ => none

def denial (id : String) (ts : Input) : Option (Event × Input) := do
  let xs := match ts with
    | .word "return" :: rest => rest
    | _ => ts
  let .word x :: .dot :: .word key :: after := xs | none
  guard (x == id)
  let k ← restricted key
  let (op,.rc :: tail) ← access after | none
  return (.denied k op,← endCall tail)

def event (id : String) : Reader Event
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => denial id xs
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (left,.comma :: more) ← probe id xs | none
    let (right,tail) ← probe id more
    return (.compare left right,← endCall tail)
  | .word "assert" :: .lp :: xs => do
    let (q,tail) ← probe id xs
    return (.compare q (.constant (.flag true)),← endCall tail)
  | .word "var" :: .word x :: .eq :: xs => do
    guard (identifier x)
    let (q,.semi :: tail) ← probe id xs | none
    return (.save x q,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: .str k :: .comma :: .lc :: after) ← site id xs | none
    guard (plain k)
    let (fs,.rp :: .semi :: rest) ← fields 12 after | none
    return (.define base k fs,rest)
  | ts => do
    let (base,.dot :: .word k :: .eq :: after) ← site id ts | none
    guard (plain (ascii k))
    let (v,.semi :: rest) ← scalar after | none
    return (.assign base (ascii k) v,rest)

def events (id : String) : Nat → Input → Option (List Event)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (s,tail) ← event id xs
    return s :: (← events id n tail)

def names (p : Program) : List String :=
  let alias := match p.decl.source with
    | .alias x => [x]
    | _ => []
  let saved := p.events.filterMap fun e => match e with
    | .save x _ => some x
    | _ => none
  p.decl.fn :: p.decl.name :: (alias ++ saved)

def parse (ts : Tokens) : Option Program := do
  guard (safeReturn ts)
  let (decl,more) ← declaration (ts.map Runtime.Token.lexeme)
  let todo ← events decl.name 64 more
  let p : Program := ⟨decl,todo⟩
  guard (distinct (names p))
  return p

theorem disjoint {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    safeReturn ts = true ∧ distinct (names p) = true := by
  unfold parse at ok
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,tail⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨valid,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨safe,valid⟩

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := Runtime.Lex.scan false (cs.length + 1) true cs
    | reject "syntax" "unsupported bound function property syntax"
  return ts

end JsProof.Test262.BoundSurface
