import Test262JSONReplacerArgumentsRun

/-! Only prior closed bindings are visible to the data declarations.
The sole supported function-valued field is a toJSON method returning
closed data or a prior reference. Neither logging state nor the
replacer itself can occur among the values being serialized. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.JSONReplacerArguments
open Objects
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONWrapper (same)
open JSONCallback (expression)
open JSONHookArguments (literal data)

abbrev lexAll := JSONForwardReplace.lexAll

def allowed (names : List String) : Nat → JSONCallback.Expr → Bool
  | 0,_ => false
  | _+1,.term v => data names 32 v
  | n+1,.record fields =>
    fields.all fun (key,v) => match v with
      | .fn (.give e) => decide (key = JSONWrite.field) && data names 32 e
      | e => allowed names n e
  | _+1,_ => false

def header (ts : Input) : Option ((String × String) × Input) := do
  let .word "var" :: .word log :: ts := ts | none
  let .word fn :: ts ← consume [.eq,.lb,.rb,.semi,.word "var"] ts | none
  let .word k :: .comma :: .word v :: .rp :: .lc :: ts ←
    consume [.eq,.word "function",.lp] ts | none
  guard (BoundInvocation.distinct [log,fn,k,v])
  let ts ← consume [.word "if",.lp,.word k,.word "#strictNe",.str [],.rp,.lc,
    .word log,.dot,.word "push",.lp,.lb,.word "this",.comma,.word k,.comma,.word v] ts
  let ts ← consume [.rb,.rp,.semi,.rc,.word "return",.word v,.semi,.rc,.semi] ts
  return ((log,fn),ts)

def vars (hidden : List String) : Nat → List String → Reader (Bindings × List String)
  | 0,_,_ => none
  | n+1,names,.word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name && !hidden.contains name && !names.contains name)
    let (expr,.semi :: ts) ← expression 32 ts | none
    guard (allowed names 32 expr)
    let ((rest,allNames),ts) ← vars hidden n (name::names) ts
    return (((name,expr)::rest,allNames),ts)
  | _+1,names,ts => some (([],names),ts)

def claims (log : String) (names : List String) : Nat → Input → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let .number index :: .rb :: .comma :: ts ←
      consume [.word "assert",.dot,.word "compareArray",.lp,.word log,.lb] ts | none
    guard (index < 4096)
    let (v,ts) ← literal names ts
    let .array [some _,some _,some _] := v | none
    return ⟨index,v⟩ :: (← claims log names n (← finish ts))

def parse (tokens : Runtime.Tokens) : Option Program := do
  let ((log,fn),ts) ← header (← JSONReviver.separated tokens)
  let ((bs,names),ts) ← vars [log,fn] 65 [] ts
  let .word obj :: ts ← consume [.word "JSON",.dot,.word "stringify",.lp] (← same ts) | none
  guard (names.contains obj)
  let ts ← consume [.comma,.word fn,.rp,.comma,.word "JSON",.dot,.word "stringify",
    .lp,.word obj,.rp] ts
  let xs ← claims log names 128 (← finish ts)
  guard (!xs.isEmpty)
  return ⟨bs,obj,xs⟩

end JsProof.Test262.JSONReplacerArguments
