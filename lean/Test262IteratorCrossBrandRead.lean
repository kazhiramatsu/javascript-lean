import Test262IteratorCrossBrandRun

/-! Borrowing const-bound prototype methods through .call.
The generator body is limited to an optional literal yield and is
never resumed. The array mapper is a dormant identity function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorCrossBrand
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Objects.Iteration.CrossBrand

abbrev lexAll := IteratorAdapt.lexAll

def mappingExpr : Reader (List Nat) := fun ts => do
  let (xs,t) ← IteratorEager.literal ts
  let .word x :: .arrow :: .word y :: .rp :: t ← consume [.dot,.word "map",.lp] t | none
  guard (BoundInvocation.identifier x && x == y)
  return (xs,t)

def field : String → Option Method
  | "next" => some .next
  | "return" => some .leave
  | "throw" => some .raise
  | _ => none

def assertion (b : Brand) (p x : String) : Reader Assertion := fun ts => do
  let (wanted,t) ← IteratorConsumer.assertion ts
  let .word methodName :: t ← consume [.word p,.dot] t | none
  let t ← consume [.dot,.word "call",.lp,.word x] t
  let t ← match b with
    | .empty => consume [.rp] t
    | .helper => consume [.lp,.rp,.rp] t
  return (⟨← field methodName,wanted⟩,← finish t)

def claims (b : Brand) (p x : String) : Nat → Input → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← assertion b p x t
    return q :: (← claims b p x n t)

def complete (b : Brand) (p x : String) (xs : List Nat) (t : Input) : Option Program := do
  guard (distinct [p,x])
  let q :: qs ← claims b p x 8 t | none
  return ⟨xs,b,q::qs⟩

def decode (ts : Input) : Option Program := do
  let .word p :: t ← consume [.word "const"] ts | none
  let t ← consume [.eq,.word "Object",.dot,.word "getPrototypeOf",.lp] t
  match t with
  | .word "Object" :: t =>
    let t ← consume [.dot,.word "getPrototypeOf",.lp,.lp,.word "function",.star,
      .lp,.rp,.lc,.rc,.rp,.lp,.rp,.rp,.rp,.semi] t
    let .word x :: .eq :: t ← consume [.word "const"] t | none
    let (xs,.semi :: t) ← mappingExpr t | none
    complete .empty p x xs t
  | t =>
    let (xs,t) ← mappingExpr t
    let .word x :: t ← consume [.rp,.semi,.word "function",.star] t | none
    let t ← consume [.lp,.rp,.lc] t
    let t ← match t with
      | .word "yield" :: .number _ :: .semi :: .rc :: t => some t
      | .rc :: t => some t
      | _ => none
    complete .helper p x xs t

def parse (ts : Tokens) : Option Program := do
  guard (IteratorInputs.arrows ts && PrototypeGuards.lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem restricted {ts : Tokens} {p} (ok : parse ts = some p) :
    IteratorInputs.arrows ts = true ∧ PrototypeGuards.lines ts = true := by
  unfold parse at ok
  obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded yes)

end JsProof.Test262.IteratorCrossBrand
