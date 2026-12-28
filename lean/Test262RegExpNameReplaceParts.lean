import Test262RegExpNameReplace

/-! A block proposal records only newly allocated objects. The
kernel checks the entire heap after executing each group of rows.
Concatenating those rows must give the unique whole-Script parse. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameReplace
open StringScripts (World)

structure Block where
  statements : Program
  added : List Objects.Object
  deriving Lean.ToExpr

def extend (h : World) (b : Block) : World :=
  {h with nodes := h.nodes ++ b.added}

def combined : List Block → Program
  | [] => []
  | b :: bs => b.statements ++ combined bs

inductive Chain : World → List Block → Prop where
  | nil : Chain h []
  | cons : execute b.statements h = some (extend h b) →
      Chain (extend h b) bs → Chain h (b :: bs)

theorem Chain.complete (steps : Chain h bs) :
    ∃ t, execute (combined bs) h = some t := by
  induction steps with
  | nil => exact ⟨_,rfl⟩
  | cons block _ ih =>
    rw [combined,continue_after block]
    exact ih

theorem checked (steps : Chain initial bs) : check (combined bs) = true := by
  obtain ⟨t,ran⟩ := steps.complete
  rw [check,ran];rfl

theorem pass_blocks {src header body a b : String} {ts : RegExpNameScan.Tokens}
    {bs : List Block} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpNameScan.lexCut a b body = .ok ts) (parsed : parse ts = some (combined bs))
    (blocks : Chain initial bs) : Pass strict (script strict src) :=
  pass_cut bind comment tokens parsed (checked blocks)

end JsProof.Test262.RegExpNameReplace
