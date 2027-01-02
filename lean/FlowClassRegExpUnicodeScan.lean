import FlowClassRegExpAdmitted
import ObjectRegExpUnicodeExec

/-! Reuse the ordinary matcher on code points. The edition governs the
    map back to UTF-16 when a search started at the middle of a pair. -/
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

open RegExpUnicode (Edition locate points result)
variable {W : Type} {vm : System W Q R}

def unicodeScan (book : Edition) (p : RegExpCore.Code) (s : Text) (n : Number) :
    Plan W Q R (Option Hit) :=
  let i := p.start n
  if i ≤ s.length then
    .read fun _ =>
      let xs := Strings.Iteration.split s
      let k := locate xs i
      (scan (RegExpCore.compile p.fold p.pattern) p.sticky k ((points xs).drop k)).bind fun r =>
        .done (r.map (result book s xs i))
  else .done none

theorem unicodeScan_iff (book p s n) :
    Implements vm (unicodeScan book p s n)
      (fun w => some (RegExpUnicode.search book p s n,w)) := by
  intro w r t
  dsimp only [unicodeScan,RegExpUnicode.search]
  by_cases inRange : p.start n ≤ s.length
  · rw [ite_eq_left inRange,ite_eq_left inRange,Runs.read_iff,← RegExpContext.standard]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,steps,done⟩
      cases (scan_iff ..).mp steps
      cases done
      rfl
    intro eq
    cases eq
    exact ⟨_,_,(scan_iff ..).mpr rfl,.done⟩
  rw [ite_eq_right inRange,ite_eq_right inRange]
  exact Implements.done _

theorem unicodeSelected {book p s n w r t} :
    Runs vm (unicodeScan book p s n) w r t ↔
      RegExpUnicode.Selected book p s n r ∧ w = t := by
  rw [unicodeScan_iff,Option.some.injEq,Prod.mk.injEq,RegExpUnicode.search_iff]

end JsProof.Flow.PatternActions
