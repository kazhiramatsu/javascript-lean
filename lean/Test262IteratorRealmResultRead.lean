import Test262IteratorRealmResultRun

/-! Distinct local and guest bindings. The fresh source of the
second collection is separate from the variable holding its result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRealmResult
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorEager (literal)

abbrev lexAll := IteratorAdapt.lexAll

def instanceClaim (arr : String) (owner : Option String) (ts : Input) :
    Option (Bool × Input) := do
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word arr,.word "instanceof"] ts
  let t ← match owner with
    | none => some t
    | some g => consume [.word g,.dot] t
  let .word b :: tail ← consume [.word "Array",.comma] t | none
  return (← bool b,← finish tail)

def observations (arr g : String) (input : List Nat) (ts : Input) : Option (Trial × Input) := do
  let (a,t) ← instanceClaim arr none ts
  let (b,t) ← instanceClaim arr (some g) t
  return (⟨input,a,b⟩,t)

def arrays (g arr : String) (ts : Input) : Option Program := do
  let (input,t) ← literal ts
  let t ← consume [.dot,.word "toArray",.lp,.rp,.semi] t
  let (first,t) ← observations arr g input t
  let t ← consume [.word arr,.eq,.word g,.dot,.word "Iterator",.dot,.word "prototype",.dot,
    .word "toArray",.dot,.word "call",.lp] t
  let (input,.rp :: .semi :: t) ← literal t | none
  let (second,[]) ← observations arr g input t | none
  return .arrays first second

def wrappers (g i : String) (ts : Input) : Option Program := do
  let (input,.semi :: .word "assert" :: .dot :: .word assertion :: t) ← literal ts | none
  guard (assertion == "sameValue" || assertion == "notSameValue")
  let t ← consume [.lp,.word i,.comma,.word "Iterator",.dot,.word "from",.lp,.word i,.rp] t
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word i,.word "!==",
    .word g,.dot,.word "Iterator",.dot,.word "from",.lp,.word i,.rp,.comma] (← finish t)
  let .word b :: t := t | none
  let [] ← finish t | none
  return .wrappers input (assertion == "sameValue") (← bool b)

def decode (ts : Input) : Option Program := do
  let (g,.word binding :: .word id :: .eq :: t) ← IteratorRealmError.guest ts | none
  guard (distinct [g,id])
  match binding with
  | "let" => arrays g id t
  | "const" => wrappers g id t
  | _ => none

def parse (ts : Tokens) := decode (ts.map Runtime.Token.lexeme)

theorem bound_names {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    ∃ g binding id t, IteratorRealmError.guest (ts.map Runtime.Token.lexeme) =
      some (g,.word binding :: .word id :: .eq :: t) ∧ distinct [g,id] = true := by
  unfold parse decode at ok
  obtain ⟨front,header,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,_,header,GeneratorMeta.guarded yes⟩
  · cases rest

end JsProof.Test262.IteratorRealmResult
