import Test262LexicalShadowLoop

/-!
A successful consumer reads both inner names in the body and both outer names after scope restoration. The declaration form controls the identity and visibility of the loop counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalShadow
open ForOf.Lexical (Answer num)
open GeneratorMeta (key)

def checkLoop (p : Plan) :=
  test p (entry p) &&
  compare (updated p).x.leave ((updated p).retired.bind ClassicForCells.Cell.leave) p.outside

theorem inside (p : Plan) :
    read (entry p).x = some (.normal p.x.inner) ∧
    read (p.y.enter p.fixed) = some (.normal p.y.inner) := by
  refine ⟨?_,current _⟩
  rw [current]
  obtain ⟨fixed,x,y,i,o⟩ := p
  cases fixed <;> rfl

theorem outside (p : Plan) :
    (updated p).x.leave = some (.normal p.x.outer) ∧
    (updated p).retired.bind ClassicForCells.Cell.leave = some (.normal p.y.outer) := by
  obtain ⟨fixed,x,y,i,o⟩ := p
  cases fixed <;> exact ⟨rfl,rfl⟩

structure Finished (p : Plan) : Prop where
  loopRun : ClassicFor.Execution (loop p) [] 2 (start p)
    ⟨.test,.normal (some .undef),updated p⟩
  bodyX : read (entry p).x = some (.normal p.inside.first)
  bodyY : read (p.y.enter p.fixed) = some (.normal p.inside.second)
  afterX : (updated p).x.leave = some (.normal p.outside.first)
  afterY : (updated p).retired.bind ClassicForCells.Cell.leave = some (.normal p.outside.second)
  write : (copy p (saved p)).counter.cell.write (num 1) = some (updated p).counter.cell
  counter : (global p (updated p)).own (key "i") =
      (if p.fixed then some (.data (num 1) true true false) else none)
  globalX : (global p (updated p)).own (key "x") = none
  globalY : (global p (updated p)).own (key "y") = none

theorem checkLoop_iff {p} : checkLoop p = true ↔ Finished p := by
  rw [checkLoop,Bool.and_eq_true,compare_iff]
  constructor
  · rintro ⟨success,x,y⟩
    obtain ⟨u,v⟩ := compare_iff.mp success
    obtain ⟨w,i,gx,gy⟩ := counter_write p
    exact ⟨completed success,u,v,x,y,w,i,gx,gy⟩
  · intro h
    exact ⟨compare_iff.mpr ⟨h.bodyX,h.bodyY⟩,h.afterX,h.afterY⟩

theorem restored_values {p} (done : Finished p) :
    p.inside.first = p.x.inner ∧ p.inside.second = p.y.inner ∧
    p.outside.first = p.x.outer ∧ p.outside.second = p.y.outer := by
  obtain ⟨bx,by_⟩ := inside p
  obtain ⟨ax,ay⟩ := outside p
  exact ⟨Answer.normal.inj (Option.some.inj (done.bodyX.symm.trans bx)),
    Answer.normal.inj (Option.some.inj (done.bodyY.symm.trans by_)),
    Answer.normal.inj (Option.some.inj (done.afterX.symm.trans ax)),
    Answer.normal.inj (Option.some.inj (done.afterY.symm.trans ay))⟩

end JsProof.Test262.LexicalShadow
