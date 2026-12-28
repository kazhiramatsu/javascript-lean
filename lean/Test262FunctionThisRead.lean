import Test262FunctionThisRun
import Test262FunctionGateTerms

/-! The caller can only invoke the named declaration or a child
function with exactly one return-this statement. All checks in a
pair must refer to the assigned result binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.FunctionThis
open BoundInvocation (Input Reader distinct scalar safeReturn)
open ForwardFailure (Home)
open JsProof.Test262.Runtime (Tokens)

def family : String → Option Family
  | "Boolean" => some .boolean
  | "Number" => some .number
  | "String" => some .string
  | "Object" => some .object
  | _ => none

def reference (home : String) : Reader ClassRef
  | .word g :: .dot :: .word x :: rest => do
    guard (g == home)
    return (⟨.other,← family x⟩,rest)
  | .word x :: rest => do return (⟨.here,← family x⟩,rest)
  | _ => none

def receiver : Reader Argument
  | .lc :: .rc :: rest => some (.object,rest)
  | .minus :: .number n :: rest => some (.literal (.number (Values.Number.ofNat n).negate),rest)
  | ts => do
    let (value,rest) ← scalar ts
    return (.literal value,rest)

def callSite (fn : String) : Reader Expression
  | .word x :: .lp :: .rp :: rest => do
    guard (fn == x)
    return (⟨false,.literal .undef⟩,rest)
  | .word x :: .dot :: .word "call" :: .lp :: ts => do
    guard (fn == x)
    let (v,.rp :: rest) ← receiver ts | none
    return (⟨false,v⟩,rest)
  | .word x :: .dot :: .word "apply" :: .lp :: ts => do
    guard (fn == x)
    let (v,.comma :: .word "Array" :: .rp :: rest) ← receiver ts | none
    return (⟨true,v⟩,rest)
  | _ => none

def truth : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def declared : Input → Option Program
  | .word "function" :: .word f :: .lp :: .rp :: .lc :: .word "return" :: .lp ::
    .word "this" :: .word "instanceof" :: .word k :: .rp :: .semi :: .rc ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    guard (BoundInvocation.identifier f)
    let (invoke,.comma :: .word expected :: more) ← callSite f ts | none
    let [] ← FunctionGate.finalCall more | none
    return .localFunction ⟨invoke,.member ⟨.here,← family k⟩ (← truth expected)⟩
  | _ => none

def event (g fn variableName : String) : Reader Event
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (op,.comma :: .word expected :: tail) ← callSite fn ts | none
    guard (expected == g || expected == "this")
    let r := if expected == g then Home.other else Home.here
    return (⟨op,.identity r⟩,← FunctionGate.finalCall tail)
  | .word assigned :: .eq :: ts => do
    let (op,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word holder :: .dot :: .word "constructor" :: .comma :: after) ← callSite fn ts | none
    let (property,more) ← reference g after
    let .word "assert" :: .lp :: .word observed :: .word "instanceof" :: next ←
      FunctionGate.finalCall more | none
    guard (assigned == variableName && holder == variableName && observed == variableName)
    let (checked,tail) ← reference g next
    return (⟨op,.pair property checked⟩,← FunctionGate.finalCall tail)
  | _ => none

def events (g fn x : String) : Nat → Input → Option (List Event)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (e,rest) ← event g fn x xs
    return e :: (← events g fn x n rest)

def child : Input → Option Program
  | .word "var" :: .word g :: .eq :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .semi ::
    .word "var" :: .word f :: .eq :: .word "new" :: .word other :: .dot ::
    .word "Function" :: .lp :: .str src :: .rp :: .semi ::
    .word "var" :: .word v :: .semi :: xs => do
    guard (distinct [g,f,v] && g == other)
    let [.word "return",.word "this",.semi] ← ForwardReceiver.inner src | none
    return .childFunction (← events g f v 32 xs)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (safeReturn ts)
  let xs := ts.map Runtime.Token.lexeme
  if let some p := child xs then return p
  declared xs

def lexAll := ForwardReceiver.lexAll

end JsProof.Test262.FunctionThis
