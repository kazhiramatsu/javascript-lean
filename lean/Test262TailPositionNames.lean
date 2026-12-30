import Test262TailPositionTrace
import Test262ConstantSites

/-!
The spelling undefined resolves to an immutable global data property. Both projected heaps recover that value when the intrinsic slot is added back. None of the active local, loop, or catch bindings shadows the name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

open Constants (Addresses Site siteAt)
open WithEval (globalScope)

def site : Site := ⟨.global,.undefined,false⟩

def expose (h : EvalCells.Heap) : EvalCells.Heap :=
  let g := h.nodes.headD {}
  let d := site.descriptor (fun _ => 0)
  {h with nodes := g.put (key "undefined") d :: h.nodes.tail}

theorem global_undefined (ids : Addresses) :
    siteAt ["globalThis"] "undefined" = some site ∧
    site.descriptor ids = .data Atom.undef.value false false false := ⟨rfl,rfl⟩

theorem unshadowed (s : Local) (n : Nat) (ks : Stack) :
    let h := expose (CallTail.publish .self)
    let t := expose (CallTail.after .self)
    let c := extend s (CallTail.current .self ks .undef n)
    c.bindings.get "undefined" = none ∧
    WithEval.fetch (CallTail.ctx "undefined") c.scope globalScope h =
      some (Atom.undef.value,h) ∧
    WithEval.fetch (CallTail.ctx "undefined") c.scope globalScope t =
      some (Atom.undef.value,t) ∧
    WithEval.fetch (CallTail.ctx "callCount") c.scope globalScope h = some (num 0,h) ∧
    WithEval.fetch (CallTail.ctx "callCount") c.scope globalScope t = some (num 1,t) ∧
    WithEval.fetch (CallTail.ctx "f") c.scope (.frame 0) h = some (CallTail.fn,h) := by
  intro h t c
  exact ⟨(untouched s (CallTail.current .self ks .undef n)).2.2.2.1,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TailPosition
