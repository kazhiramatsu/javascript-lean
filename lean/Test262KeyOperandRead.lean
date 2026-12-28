import Test262KeyOperandStatements

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand

def names : List Setup → List String
  | [] => []
  | .record x _ :: xs | .marker x :: xs | .closure x :: xs | .construct x _ :: xs =>
    x :: names xs
  | .inherit .. :: xs | .write .. :: xs => names xs

def available (h : World) : Test → Bool
  | .owns x _ => (h.extra.data.lookup x).isSome
  | .marker x _ => (h.extra.flags.lookup x).isSome
  | _ => true

def closed (p : Program) (desc : Option String) : Bool := Id.run do
  if !(BoundInvocation.distinct (desc.toList ++ names p.setup)) then return false
  let some h := build initial p.setup | return false
  if !(prepare h p.request).isSome then return false
  return (p.typeError || !p.assertions.isEmpty) && p.assertions.all (available h)

def parse (ts : Tokens) : Option Program := do
  let (defs,more) ← preamble 24 ts
  let ((r,err,desc),tail) ← request more
  let tests ← suffixTests desc 32 tail
  let p := Program.mk defs r err tests
  guard (closed p desc)
  return p

theorem well_scoped {ts p} (ok : parse ts = some p) :
    ∃ desc, closed p desc = true := by
  unfold parse at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨⟨_,_,d⟩,_⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨tests,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨yes,ok⟩ := DescriptorScripts.guard_then.mp ok
  cases ok
  exact ⟨d,yes⟩

end JsProof.Test262.KeyOperand
