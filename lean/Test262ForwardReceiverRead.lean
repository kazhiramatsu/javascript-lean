import Test262ForwardReceiverCall
import Test262Source

/-! Read the entire assertion list and an optional final var.
The latter contributes an undefined binding before the call occurs.
Global var names and accessible property keys are kept separate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardReceiver
open BoundInvocation (Input Reader scalar distinct identifier safeReturn)
open JsProof.Test262.Runtime (Tokens)

def observedBase : Reader Base
  | .word "this" :: rest => some (.global,rest)
  | .word x :: rest => do guard (identifier x); return (.binding x,rest)
  | _ => none

def probe (ts : Input) : Option ((Bool × Base × Option String) × Input) := do
  let (ty,xs) := match ts with
    | .word "typeof" :: rest => (true,rest)
    | _ => (false,ts)
  let (b,after) ← observedBase xs
  if let some (k,more) := field after then return ((ty,b,some k),more)
  return ((ty,b,none),after)

def ending : Input → Option Input
  | .rp :: .semi :: ts | .comma :: .str _ :: .rp :: .semi :: ts => some ts
  | [.rp] | [.comma,.str _,.rp] => some []
  | _ => none

def assertion : Reader Observation
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ((ty,b,k),.comma :: rest) ← probe ts | none
    let (d,after) ← scalar rest
    return (⟨ty,b,k,d⟩,← ending after)
  | .word "assert" :: .lp :: ts => do
    let ((ty,b,k),rest) ← probe ts
    return (⟨ty,b,k,.flag true⟩,← ending rest)
  | _ => none

def assertions : Nat → Input → Option (List Observation × Option String)
  | _,[] => some ([],none)
  | _,[.word "var",.word x,.semi] => some ([],some x)
  | 0,_ => none
  | n+1,ts => do
    let (q,after) ← assertion ts
    let (rest,hoist) ← assertions n after
    return (q::rest,hoist)

def hoisted (initial : Option (String × Seed)) : Option String → Option (Option (String × Seed))
  | none => some initial
  | some x => do
    guard initial.isNone
    return some (x,.literal .undef)

def complete (initial : Option (String × Seed)) (op : Invocation) (qs : List Observation)
    (hoist : Option String) : Option Program := do
  let input ← hoisted initial hoist
  let p : Program := ⟨input,op,qs⟩
  guard (distinct (names p) && !reserved p && inScope p)
  return p

def parse (ts : Tokens) : Option Program := do
  guard (safeReturn ts)
  let (held,xs) ← named (ts.map Runtime.Token.lexeme)
  let (initial,more) ← subject xs
  let (op,after) ← statement held more
  let (qs,hoist) ← assertions 32 after
  complete initial op qs hoist

theorem scoped_script {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    safeReturn ts = true ∧ distinct (names p) = true ∧ reserved p = false ∧ inScope p = true := by
  obtain ⟨safe,s1⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,s2⟩ := Objects.Assign.bind_some_iff.mp s1
  obtain ⟨⟨_,_⟩,_,s3⟩ := Objects.Assign.bind_some_iff.mp s2
  obtain ⟨⟨_,_⟩,_,s4⟩ := Objects.Assign.bind_some_iff.mp s3
  obtain ⟨⟨_,_⟩,_,s5⟩ := Objects.Assign.bind_some_iff.mp s4
  obtain ⟨_,_,tail⟩ := Objects.Assign.bind_some_iff.mp s5
  obtain ⟨scopedNames,eq⟩ := DescriptorScripts.guard_then.mp tail
  cases eq
  obtain ⟨⟨seen,unreserved⟩,scope⟩ := And.imp_left Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp scopedNames)
  rw [Bool.not_eq_true'] at unreserved
  exact ⟨safe,seen,unreserved,scope⟩

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := Runtime.Lex.scan false (cs.length + 1) true cs
    | reject "syntax" "unsupported invocation syntax"
  return ts

end JsProof.Test262.ForwardReceiver
