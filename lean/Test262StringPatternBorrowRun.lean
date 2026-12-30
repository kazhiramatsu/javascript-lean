import Test262StringPatternBorrowObserve

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternBorrow
open Objects
open StringScripts (World)

def run (f : Frame) (m : Method) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do run f m (← step f m h r) rs

inductive Runs (f : Frame) (m : Method) : World → List Row → World → Prop where
  | done : Runs f m h [] h
  | more : Step f m h r t → Runs f m t rs u → Runs f m h (r::rs) u

theorem runs (ok : run f m h rs = some t) : Runs f m h rs t := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨_,one,done⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih done)

structure Program where
  input : Input
  method : Method
  rows : List Row
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  guard (!p.rows.isEmpty)
  let (f,h) ← prepare p.method p.input
  run f p.method h p.rows

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ f h u, Prepared p.method p.input f h ∧ Runs f p.method h p.rows u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some u =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp res
    obtain ⟨⟨f,h⟩,pre,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,_,_,prepared pre,runs done⟩

end JsProof.Test262.StringPatternBorrow
