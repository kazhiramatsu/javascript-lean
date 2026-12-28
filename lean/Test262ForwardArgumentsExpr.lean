import Test262ForwardArgumentsTerms

/-! A closed dynamic construction and immediate call. A generated
fragment must name the sole object whose deterministic toString is
declared in the script. Calls with unknown arity or a missing argument
vector are outside the profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardArguments
open BoundInvocation (Input Reader identifier)

def producer : Reader (Option Generator)
  | .word "var" :: .word i :: .eq :: .number 0 :: .semi ::
    .word "var" :: .word p :: .eq :: .lc :: .word "toString" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .str stem :: .plus ::
    .lp :: .increment :: .word j :: .rp :: .semi :: .rc :: .rc :: .semi :: ts => do
    guard (i == j && stem.length ≤ 128)
    return (some ⟨i,p,stem⟩,ts)
  | ts => some (none,ts)

def emptyObject : Reader (Option String)
  | .word "var" :: .word x :: .eq :: .lc :: .rc :: .semi :: ts => some (some x,ts)
  | ts => some (none,ts)

def fragments : Nat → Reader Source
  | 0,_ => none
  | _+1,.str text :: .rp :: rest => some (⟨[],text⟩,rest)
  | n+1,.str s :: .comma :: more => do
    let (source,rest) ← fragments n more
    return ({ source with parts := .literal s :: source.parts },rest)
  | n+1,.word x :: .comma :: more => do
    guard (identifier x)
    let (source,rest) ← fragments n more
    return ({ source with parts := .generated x :: source.parts },rest)
  | _+1,_ => none

def dynamicFunction : Reader Source
  | .word "Function" :: .lp :: ts
  | .word "new" :: .word "Function" :: .lp :: ts => fragments 33 ts
  | _ => none

def selfArg : Reader Receiver
  | .word "null" :: .comma :: ts => some (.nullish .null,ts)
  | .word "undefined" :: .comma :: ts => some (.nullish .undef,ts)
  | .word "void" :: .number 0 :: .comma :: ts => some (.nullish .undef,ts)
  | .word "this" :: .comma :: ts => some (.current,ts)
  | .word x :: .comma :: ts => do
    guard (identifier x)
    return (.binding x,ts)
  | _ => none

def site (ts : Input) : Option (Site × Input) := do
  let (src,afterTarget) ← dynamicFunction ts
  let (op,more) ← ForwardReceiver.method afterTarget
  let (receiver,rest) ← selfArg more
  let (args,after) ← inputs 64 rest
  let isApply := match op with | .call => false | .apply => true
  guard (!isApply || args.length == 1)
  return (⟨src,receiver,isApply,args⟩,after)

theorem arity {ts : Input} {call : Site} {tail : Input}
    (ok : site ts = some (call,tail)) (app : call.apply = true) :
    call.operands.length = 1 := by
  obtain ⟨⟨src,head⟩,_,step⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨op,_⟩,_,args⟩ := Objects.Assign.bind_some_iff.mp step
  obtain ⟨⟨_,_⟩,_,supplied⟩ := Objects.Assign.bind_some_iff.mp args
  obtain ⟨⟨_,_⟩,_,rest⟩ := Objects.Assign.bind_some_iff.mp supplied
  obtain ⟨size,eq⟩ := DescriptorScripts.guard_then.mp rest
  cases eq
  cases op with
  | call => cases app
  | apply => exact Nat.eq_of_beq_eq_true size

end JsProof.Test262.ForwardArguments
