import Test262InheritedSteps

/-! Whole-source certificates retain declaration instantiation, the
constructor's ordinary Set and Get, the array brand, method search
and the resulting iteration and assertion judgments. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.InheritedScripts
open Objects

def Completes (p : Program) : Prop :=
  p.items.any called = true ∧ p.items.any tested = true ∧
    ∃ functions start final, Prepared p functions start ∧ Sequence functions start p.items final

theorem completes_iff (p : Program) : check p = true ↔ Completes p := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨call,test⟩,ok⟩
    cases result : execute p with
    | none => rw [result] at ok; cases ok
    | some after =>
      obtain ⟨⟨functions,start⟩,ready,done⟩ := Assign.bind_some_iff.mp result
      exact ⟨call,test,_,_,after,bootstrap_iff.mp ready,(run_iff _ _ _ _).mp done⟩
  · rintro ⟨call,test,functions,start,after,ready,steps⟩
    have done : execute p = some after :=
      Assign.bind_some_iff.mpr ⟨_,bootstrap_iff.mpr ready,(run_iff _ _ _ _).mpr steps⟩
    rw [done]
    exact ⟨⟨call,test⟩,rfl⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strictMode effective ts ∧ parse ts = some p ∧ Completes p

theorem pass {src header body : String} {ts : Lex.Tokens}
    {p : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strictMode,parsed,(completes_iff p).mp ok⟩

end JsProof.Test262.InheritedScripts
