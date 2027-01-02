import FlowClassRegExpNamedArray

/-! A global search must complete its lastIndex write before allocating
    either result object. An unsuccessful write becomes a TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpCore (Hit AnswerId)
open RegExpUnit (Ops)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def namedCommit (m : Methods S Q R) (ops : Ops S) (p : RegExpNames.Program) (s : Text)
    (i : ObjectId) (r : Option Hit) : Code S Q R AnswerId :=
  let result := namedArray ops.arrayPrototype s p.names r
  if p.global then
    next (write m ops i (RegExpCore.last r)) fun ok =>
      if ok then result else .done .typeError
  else result

theorem namedCommit_iff (ok : Models sys m ops) (p s i r) :
    Implements sys (namedCommit m ops p s i r)
      (RegExpNames.publish ops p s i r) := by
  intro h out t
  dsimp only [namedCommit,RegExpNames.publish]
  cases p.global
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),namedArray_iff]
  · refine chain (write_iff ok i (RegExpCore.last r))
      (k := fun b => if b then namedArray ops.arrayPrototype s p.names r else .done .typeError)
      (g := fun b u => some (if b then RegExpNames.build ops.arrayPrototype s p.names r u
        else (.typeError,u))) ?_
    intro b
    cases b
    · exact Implements.done _
    · exact namedArray_iff ..

theorem named_denied (ok : Models sys m ops) {p : RegExpNames.Program} (global : p.global = true)
    {s i r h t} (denied : RegExpCore.Written ops i (RegExpCore.last r) h (.normal false,t)) :
    Runs sys (namedCommit m ops p s i r) h .typeError t := by
  have wrote : RegExpCore.write ops i (RegExpCore.last r) h = some (.normal false,t) :=
    Objects.set_iff.mp denied
  rw [namedCommit_iff ok,RegExpNames.publish,ite_eq_left global,wrote]
  rfl

end JsProof.Flow.PatternActions
