import FlowClassRegExpUnicodeExec
import ObjectRegExpNamedExec

/-! On success create the result first. A named group then creates its
    own null-prototype record. A failed match cannot allocate anything. -/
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

open RegExpNames (Names hasNames attached groups)

def namedArray (proto : ObjectId) (s : Text) (ns : Names) :
    Option Hit → Code S Q R AnswerId
  | none => .done (.normal none)
  | some hit =>
    if hasNames ns then
      .read fun h =>
        let (i,t) := h.allocate (attached proto s ns.length hit (h.nodes.length+1))
        .write t (.read fun u =>
          .write (u.allocate (groups hit.stop ns)).2 (.done (.normal (some i))))
    else materialize proto s ns.length (some hit)

theorem namedArray_iff (proto s ns r) :
    Implements sys (namedArray proto s ns r)
      (fun h => some (RegExpNames.build proto s ns r h)) := by
  intro h out t
  cases r with
  | none => exact Implements.done _
  | some hit =>
    dsimp only [namedArray,RegExpNames.build]
    cases hasNames ns
    · rw [ite_eq_right (by decide),ite_eq_right (by decide),materialize_iff]
    · rw [ite_eq_left rfl,ite_eq_left rfl,Runs.read_iff,Runs.write_iff,Runs.read_iff,
        Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem named_result {proto s r h out t} {ns : Names} (fit : ns.length < Arrays.maxLength) :
    Runs sys (namedArray proto s ns r) h out t ↔ RegExpNames.Built proto s ns h r (out,t) := by
  rw [namedArray_iff,Option.some.injEq,RegExpNames.built_iff fit]

end JsProof.Flow.PatternActions
