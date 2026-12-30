import ObjectRegExpContextExec

/-! §22.2.7.2. Every normally completed global or sticky invocation
has a successful lastIndex write. This includes zero-width matches
and failures. Materialization occurs only in the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open RegExpUnit (Ops)
open RegExpCore (Written last Materialized)
variable {S : Type} {ops : Ops S} {p : Rule} {h t : Heap S}

def CursorWrite (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId)
    (s : Values.Text) (a : RegExpCore.AnswerId) (t : Heap S) :=
  ∃ old u n v r z,
    Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel (.normal old,u) ∧
    Strings.Coerced ops.strings u old .number ops.strings.codec.asNumber (.normal n,v) ∧
    p.Selected s n r ∧ Written ops i (last r) v (.normal true,z) ∧
    Materialized ops.arrayPrototype s p.count z r (.normal a,t)

theorem cursor_write (step : Executed ops p h i s (.normal a,t))
    (active : p.header.stateful = true) : CursorWrite ops p h i s a t := by
  obtain ⟨_,ready⟩ := step
  cases ready with
  | normal read next =>
    cases next with
    | normal number committed =>
      obtain ⟨r,selected,finish⟩ := committed
      rw [RegExpCore.Committed,ite_eq_left active] at finish
      cases finish with
      | normal update build =>
        rename_i ok z
        cases ok with
        | false => cases build
        | true => exact ⟨_,_,_,_,r,z,read,number,selected,update,build⟩

end JsProof.Objects.RegExpContext
