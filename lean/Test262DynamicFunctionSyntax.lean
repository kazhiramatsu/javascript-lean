import Test262DynamicFunctionCoerce

/-! FormalParameters and FunctionBody are read independently. The accepted
positive fragment consists of simple identifiers and a single directive-free
body, so there are no parameter defaults or use-strict early errors. Other
syntax remains unsupported unless a specific grammar conflict is witnessed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction
open BoundInvocation (Input Reader)
open Values (Text)

def scalar : Reader Scalar
  | .word "void" :: .number _ :: ts => some (.literal .undef,ts)
  | .number n :: ts => some (.natural n,ts)
  | .tenths n d :: ts => do
    guard (decide (d < 10))
    let value ← NumericText.evaluate (some (.decimal false (10*n + d) (-1)))
    return (.literal (.number value),ts)
  | ts => do
    let (v,rest) ← BoundInvocation.scalar ts
    return (.literal v,rest)

inductive Body where
  | implicit
  | current
  | constant (value : Scalar)
  | sum (name : String) (rest : List String)
  | argument (index : Nat)
  deriving Repr, Lean.ToExpr

structure Code where
  formals : List String
  body : Body
  deriving Repr, Lean.ToExpr

inductive Compilation where
  | syntaxError
  | function (code : Code)

def inner (xs : Text) : Option Input := do
  guard (!xs.contains 47)
  ForwardReceiver.inner xs

def simpleNames : Input → Option (List String)
  | [] => some []
  | [.word x] => do guard (JsProof.identifier x); return [x]
  | .word x :: .comma :: ts => do
    guard (JsProof.identifier x)
    return x :: (← simpleNames ts)
  | _ => none

def invalidStart : Input → Bool
  | .number _ :: _ | .tenths _ _ :: _ => true
  | .word _ :: .semi :: _ => true
  | .word x :: _ => ["true","false","null","this","new","return"].contains x
  | _ => false

def invalidBody : Input → Bool
  | .word "var" :: .number _ :: _ => true
  | [.lb,.word a,.word b,.rb] => JsProof.identifier a && JsProof.identifier b
  | _ => false

def endOfBody : Input → Bool
  | [] | [.semi] => true
  | _ => false

def terms (params : List String) : Input → Option (List String)
  | [] | [.semi] => some []
  | .plus :: .word x :: ts => do
    guard (params.contains x)
    return x::(← terms params ts)
  | _ => none

def returned (params : List String) : Input → Option Body
  | .word "this" :: rest => do guard (endOfBody rest); return .current
  | .word "arguments" :: .lb :: .number i :: .rb :: rest => do
    guard (endOfBody rest && decide (i ≤ 128))
    return .argument i
  | ts => do
    if let .word x :: rest := ts then
      if params.contains x then return .sum x (← terms params rest)
    let (v,rest) ← scalar ts
    guard (endOfBody rest)
    return .constant v

def body (params : List String) : Input → Option Body
  | [] | [.semi] => some .implicit
  | .word "return" :: rest => returned params rest
  | ts => do
    let (v,rest) ← scalar ts
    guard (endOfBody rest)
    if let .literal (.text _) := v then none
    return .implicit

def compile (src : Source) : Option Compilation := do
  guard (decide (src.parameters.length + src.body.length + 32 ≤ 9007199254740991))
  let params ← inner src.parameters
  if invalidStart params then return .syntaxError
  let names ← simpleNames params
  let statements ← inner src.body
  if invalidBody statements then return .syntaxError
  return .function ⟨names,← body names statements⟩

theorem compiled {src : Source} {f : Code} (ok : compile src = some (.function f)) :
    ∃ params statements,
      inner src.parameters = some params ∧ simpleNames params = some f.formals ∧
      inner src.body = some statements ∧ body f.formals statements = some f.body := by
  unfold compile at ok
  obtain ⟨_,after⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨ps,lex,tail⟩ := Objects.Assign.bind_some_iff.mp after
  cases bad : invalidStart ps with
  | true => rw [bad] at tail; cases tail
  | false =>
    rw [bad] at tail
    obtain ⟨names,parsed,rest⟩ := Objects.Assign.bind_some_iff.mp tail
    obtain ⟨ts,src,more⟩ := Objects.Assign.bind_some_iff.mp rest
    cases fail : invalidBody ts with
    | true => rw [fail] at more; cases more
    | false =>
      rw [fail] at more
      obtain ⟨b,read,eq⟩ := Objects.Assign.bind_some_iff.mp more
      cases eq
      exact ⟨ps,ts,lex,parsed,src,read⟩

theorem conflict {src : Source} (ok : compile src = some .syntaxError) :
    ∃ ps, inner src.parameters = some ps ∧
      (invalidStart ps = true ∨ ∃ names ts, simpleNames ps = some names ∧
        inner src.body = some ts ∧ invalidBody ts = true) := by
  unfold compile at ok
  obtain ⟨_,after⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨ps,lex,tail⟩ := Objects.Assign.bind_some_iff.mp after
  refine ⟨ps,lex,?_⟩
  cases bad : invalidStart ps with
  | true => exact .inl rfl
  | false =>
    rw [bad] at tail
    obtain ⟨names,parsed,rest⟩ := Objects.Assign.bind_some_iff.mp tail
    obtain ⟨ts,src,more⟩ := Objects.Assign.bind_some_iff.mp rest
    cases fail : invalidBody ts with
    | true => exact .inr ⟨names,ts,parsed,src,fail⟩
    | false =>
      rw [fail] at more
      obtain ⟨_,_,eq⟩ := Objects.Assign.bind_some_iff.mp more
      cases eq

end JsProof.Test262.DynamicFunction
