import Test262FunctionLiteralClosureTables

/-! Carry state from the first conversion to the second. Compare only the resulting strings. Neither method body executes on these paths. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

def compare (p : Layout) : Option Bool := do
  let (v,t) ← append (rightAllocation p).heap (leftAllocation p).table p.first
  let (w,_) ← append t (rightAllocation p).table p.second
  return decide (v = w)

def Compared (p : Layout) :=
  let a := leftAllocation p
  let b := rightAllocation p
  a.table ≠ b.table ∧ a.method ≠ b.method ∧
    Literal b.heap a p ∧ Literal b.heap b p ∧
    ∃ t u v, Appended b.heap a.table p.first v t ∧ Appended t b.table p.second v u

theorem compared {p} (hit : compare p = some true) : Compared p := by
  unfold compare at hit
  obtain ⟨⟨v,t⟩,a,r⟩ := unpack hit
  obtain ⟨⟨w,u⟩,b,r⟩ := unpack r
  have eq : v = w := of_decide_eq_true (Option.some.inj r)
  subst w
  exact ⟨(separate p).1,(separate p).2.1,(both p).1,(both p).2,t,u,v,appended a,appended b⟩

end JsProof.Test262.FunctionLiteralClosure
