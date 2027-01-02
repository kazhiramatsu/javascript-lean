import FlowResizeIterationLogical

/-! The live view, byte block and cursor travel together. Read the
current witness on each request. Only a successful yield can reach
the transfer site. A terminal request never executes that site. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}
open TypedResizeComposition (adjust adjust_iff)
open Flow.Linear (fetch_runs)
abbrev Frame := IteratorResize.State × Block × Level

def transfer (e : Element) (p : IteratorResize.Plan) : Code Frame Unit :=
  .read fun w => match w.1.due p with
    | none => .done ()
    | some n =>
      (isolate w.2.1 (adjust 0 (n*e.bytes) true)).bind fun
        | (false,_) => .blocked "resize refused"
        | (true,c) => .write (w.1.applyResize n,c,w.2.2) (.done ())

theorem transfer_iff : Runs machine (transfer e p) (s,b,w) () (t,c,u) ↔
    Transfer e p s b t c ∧ w = u := by
  rw [transfer,Runs.read_iff]
  constructor
  · intro run
    cases due : s.due p with
    | none =>
      simp only [due] at run
      cases run
      exact ⟨.keep due,rfl⟩
    | some n =>
      simp only [due] at run
      obtain ⟨⟨ok,mem⟩,_,applied,more⟩ := Runs.bind_iff.mp run
      obtain ⟨changed,rfl⟩ := isolate_iff.mp applied
      cases ok with
      | false => cases more
      | true =>
        cases Runs.write_iff.mp more
        exact ⟨.change due (adjust_iff.mp (Flow.VM.execution_iff.mpr changed)),rfl⟩
  · rintro ⟨step,rfl⟩
    cases step with
    | keep due => simp only [due]; exact .done
    | change due changed =>
      simp only [due]
      exact Runs.bind_iff.mpr ⟨(true,c),_,isolate_iff.mpr
        ⟨Flow.VM.execution_iff.mp (adjust_iff.mpr changed),rfl⟩,.write .done⟩

def advance (e : Element) (le : Bool) (p : IteratorResize.Plan) (x : Row) :
    Code Frame Answer :=
  .read fun w => Flow.Linear.fetch (request p.region e le w.2.1 w.2.2) fun
    | .normal reply => .write (w.1.push x,w.2.1,reply.2)
        ((transfer e p).bind fun _ => .done reply)
    | _ => .blocked "expected another iterator result"

theorem advance_iff : Runs machine (advance e le p x) (s,b,w) out (t,c,u) ↔
    request p.region e le b w = some (.normal out) ∧
      Transfer e p (s.push x) b t c ∧ out.2 = u := by
  rw [advance,Runs.read_iff,fetch_runs]
  constructor
  · rintro ⟨actual,seen,ran⟩
    cases actual with
    | normal ans =>
      obtain ⟨⟨⟩,_,step,done⟩ := Runs.bind_iff.mp (Runs.write_iff.mp ran)
      cases done
      exact ⟨seen,transfer_iff.mp step⟩
    | _ => cases ran
  · rintro ⟨seen,move,rfl⟩
    exact ⟨_,seen,.write (Runs.bind_iff.mpr
      ⟨(),_,transfer_iff.mpr ⟨move,rfl⟩,.done⟩)⟩

end JsProof.Test262.ResizeIteration
