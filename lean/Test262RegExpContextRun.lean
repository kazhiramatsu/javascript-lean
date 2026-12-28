import Test262RegExpContextCall

/-! Match selection, index updates and result allocation precede
all observations. The witness ties original flags, ordinary own
lastIndex and the compiled term to one freshly allocated receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpContext
open Objects
open RegExpLiteral (Call)
open StringScripts (World)

structure Program where
  source : Literal
  call : Call
  deriving Lean.ToExpr

abbrev initial := RegExpOperand.initial

def evaluate (p : Program) (i : ObjectId) (h : World) := do
  let c := p.call
  let (.normal a,t) ← invoke p.source.rule i c.method c.input h | none
  RegExpLiteral.observe t (project c.method a) c.goal

def Checked (p : Program) (i : ObjectId) (h u : World) :=
  ∃ a t, Invoked p.source.rule i p.call.method p.call.input h (.normal a,t) ∧
    RegExpLiteral.Observed t (project p.call.method a) p.call.goal u

theorem checked (ok : evaluate p i h = some u) : Checked p i h u := by
  obtain ⟨⟨result,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases done
  | normal a => exact ⟨a,t,invoked hit,RegExpLiteral.observed done⟩

def start (p : Program) := StringFlags.create ⟨initial,{}⟩ p.source.flags

def check (p : Program) := (evaluate p (start p).1 (start p).2.heap).isSome

def Verified (p : Program) :=
  let z := start p
  initial.node z.1 = none ∧ z.2.heap.node z.1 = some StringFlags.literal ∧
    StringFlags.original z.2.scope z.1 = some p.source.flags ∧
    ∃ u, Checked p z.1 z.2.heap u

theorem verified (ok : check p = true) : Verified p := by
  have alloc := StringFlags.fresh ⟨initial,{}⟩ p.source.flags
  cases hit : evaluate p (start p).1 (start p).2.heap with
  | none => rw [check,hit] at ok;cases ok
  | some u => exact ⟨alloc.1,alloc.2.1,alloc.2.2.1,u,checked hit⟩

end JsProof.Test262.RegExpContext
