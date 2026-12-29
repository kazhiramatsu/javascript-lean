import Test262JSONRawBrandRun

/-! Expand a dense primitive for-of loop. Only side-effect-free
literals are substituted for the iteration binding. Each test can
use either sign and can call rawJSON before the brand test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRawBrand
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONRaw (Argument argument)

abbrev lexAll := JSONRaw.lexAll

def head (ts : Input) : Option (Bool × Input) := do
  let ts ← consume [.word "assert",.lp] ts
  let (want,ts) := match ts with
    | .bang :: tail => (false,tail)
    | _ => (true,ts)
  let ts ← consume [.word "JSON",.dot,.word "isRawJSON",.lp] ts
  return (want,ts)

def subject (ts : Input) : Option (Expr × Input) := do
  if let some (input,tail) := JSONRaw.call ts then return (.raw input,tail)
  if let .lc :: .word "rawJSON" :: .colon :: .str xs :: .rc :: tail := ts then
    return (.copy xs,tail)
  let (a,tail) ← argument ts
  return (.input a,tail)

def direct (ts : Input) : Option (Assertion × Input) := do
  let (expect,ts) ← head ts
  let (expr,.rp :: tail) ← subject ts | none
  return (⟨expr,expect⟩,← finish tail)

def scalar : Argument → Bool
  | .plain _ | .number _ => true
  | _ => false

def items : Nat → Reader (List Argument)
  | 0,_ => none
  | _+1,.rb :: rest => some ([],rest)
  | n+1,ts => do
    let (x,ts) ← argument ts
    guard (scalar x)
    match ts with
    | .rb :: rest => return ([x],rest)
    | .comma :: rest =>
      let (xs,tail) ← items n rest
      return (x::xs,tail)
    | _ => none

structure Pattern where
  wrap : Bool
  expect : Bool

def Pattern.fill (p : Pattern) (a : Argument) : Assertion :=
  ⟨if p.wrap then .raw a else .input a,p.expect⟩

def pattern (param : String) (ts : Input) : Option (Pattern × Input) := do
  let (want,ts) ← head ts
  if let .word x :: .rp :: tail := ts then
    guard (x = param)
    return (⟨false,want⟩,← finish tail)
  let ts ← consume [.word "JSON",.dot,.word "rawJSON",.lp,.word param,.rp,.rp] ts
  return (⟨true,want⟩,← finish ts)

def patterns (param : String) : Nat → Reader (List Pattern)
  | 0,_ => none
  | _+1,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (p,ts) ← pattern param ts
    let (ps,rest) ← patterns param n ts
    return (p::ps,rest)

def expand (tests : List Pattern) : List Argument → Program
  | [] => []
  | a::as => tests.map (fun p => p.fill a) ++ expand tests as

private theorem append_first {a : Assertion} {xs} (hit : a ∈ xs) (ys : Program) :
    a ∈ xs ++ ys := by
  induction hit with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem append_rest {a : Assertion} {ys : Program} (hit : a ∈ ys) (xs : Program) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => exact hit
  | cons _ _ ih => exact .tail _ ih

theorem every {values tests a p} (arg : a ∈ values) (test : p ∈ tests) :
    p.fill a ∈ expand tests values := by
  induction arg with
  | head =>
    rw [expand]
    apply append_first
    induction test with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  | tail _ _ ih => rw [expand];exact append_rest ih _

theorem loop_observed {values tests tail a p}
    (proof : Verified (expand tests values ++ tail)) (arg : a ∈ values) (test : p ∈ tests) :
    branded (p.fill a).expr = p.expect := by
  obtain ⟨_,done⟩ := proof
  exact observes done _ (append_first (every arg test) tail)

def loop : Reader Program
  | .word "const" :: .word source :: .eq :: .lb :: ts => do
    let (values,.semi :: .word "for" :: .lp :: .word "const" :: .word param :: ts) ←
      items 257 ts | none
    guard (BoundInvocation.distinct [source,param] && !values.isEmpty)
    let ts ← consume [.word "of",.word source,.rp,.lc] ts
    let (tests,ts) ← patterns param 65 ts
    guard (!tests.isEmpty)
    return (expand tests values,ts)
  | _ => none

def statements : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (a,ts) ← direct ts
    return a :: (← statements n ts)

def parse (ts : Runtime.Tokens) : Option Program := do
  let ts ← JSONRaw.separated ts
  guard (!ts.isEmpty)
  if let .word "const" :: _ := ts then
    let (tests,tail) ← loop ts
    return tests ++ (← statements 257 tail)
  statements 257 ts

end JsProof.Test262.JSONRawBrand
