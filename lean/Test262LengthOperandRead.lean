import Test262LengthOperandSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open KeyOperand (World Tokens K)

def names : List Setup → List String
  | [] => []
  | .localInit step::tail => KeyOperand.names [step] ++ names tail
  | .descriptor x _::tail => x::names tail
  | .define .. ::tail => names tail

def marked (h : World) : Test → Bool
  | .flag x _ => (h.extra.flags.lookup x).isSome
  | .length _ => true

def closed (p : Program) : Bool := Id.run do
  if !BoundInvocation.distinct (p.arrayName::names p.setup) then return false
  let some (_,h) := start p | return false
  if !p.assertions.all (marked h) then return false
  match p.expectation with
  | .normal => return !p.assertions.isEmpty
  | _ => return true

def parse : Tokens → Option Program
  | .word "var" :: .word x :: .eq :: .lb :: .rb :: .semi :: ts => do
    let (setup,more) ← preamble 32 ts
    let ((many,d,expected),tail) ← request x more
    let checks ← tests x 32 tail
    let p := Program.mk x setup many d expected checks
    guard (closed p)
    return p
  | _ => none

theorem complete {ts p} (ok : parse ts = some p) :
    closed p = true ∧ ∃ tail, tests p.arrayName 32 tail = some p.assertions := by
  unfold parse at ok
  split at ok
  · obtain ⟨⟨_,_⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨⟨_,_,_⟩,tail⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨checks,hit,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨scope,eq⟩ := DescriptorScripts.guard_then.mp ok
    cases eq
    exact ⟨scope,tail,hit⟩
  · cases ok

end JsProof.Test262.LengthOperand
