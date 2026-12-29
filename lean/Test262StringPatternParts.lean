import Test262StringPatternLoop

/-! A residual statement or iteration and its continuation. Each tick
executes at most one match, including the repeated length reads and
both sides of the comparison. Its equation plugs into the existing
loop and run functions without any bound on the number of cuts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternValues.Parts
open Objects
open StringScripts (World)
open StringPattern (Pattern)
open RegExpArray (guardAt)

inductive Task where
  | sequence (ops : List Operation)
  | body (p : Pattern) (remaining cursor : Nat) (rest : List Operation)
  deriving Lean.ToExpr

def resume (f : Frame) (h : World) : Task → Option World
  | .sequence ops => run f h ops
  | .body p n i rest => do
    let a ← f.table
    let t ← loop f a p n i h
    run f t rest

def tick (f : Frame) (h : World) : Task → Option (Task × World)
  | .sequence [] => some (.sequence [],h)
  | .sequence (.one r :: rest) => do
    let t ← compare f 0 h r
    return (.sequence rest,t)
  | .sequence (.each p :: rest) => do
    let a ← f.table
    guard (decide (a.size ≤ 64))
    return (.body p a.size 0 rest,h)
  | .body p 0 i rest => do
    let a ← f.table
    let t ← loop f a p 0 i h
    return (.sequence rest,t)
  | .body p (n+1) i rest => do
    let a ← f.table
    guard (decide (length a h) && guardAt i a.size)
    let t ← compare f i h (indexRow p)
    return (.body p n (i+1) rest,t)

theorem stitch (first : tick f h x = some (y,t))
    (tail : resume f t y = some u) : resume f h x = some u := by
  cases x with
  | sequence ops =>
    cases ops with
    | nil => cases first;exact tail
    | cons op rest =>
      cases op with
      | one =>
        rw [tick] at first
        obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp first
        cases done
        exact Assign.bind_some_iff.mpr ⟨_,hit,tail⟩
      | each p =>
        rw [tick] at first
        obtain ⟨a,tab,rest1⟩ := Assign.bind_some_iff.mp first
        obtain ⟨_,cap,done⟩ := Assign.bind_some_iff.mp rest1
        cases done
        rw [resume] at tail
        obtain ⟨b,tab2,after⟩ := Assign.bind_some_iff.mp tail
        cases Option.some.inj (tab.symm.trans tab2)
        obtain ⟨v,body,finish⟩ := Assign.bind_some_iff.mp after
        refine Assign.bind_some_iff.mpr ⟨_,?_,finish⟩
        rw [step]
        exact Assign.bind_some_iff.mpr ⟨_,tab,Assign.bind_some_iff.mpr ⟨_,cap,body⟩⟩
  | body p n i rest =>
    cases n with
    | zero =>
      rw [tick] at first
      obtain ⟨a,tab,rest1⟩ := Assign.bind_some_iff.mp first
      obtain ⟨_,body,done⟩ := Assign.bind_some_iff.mp rest1
      cases done
      rw [resume]
      exact Assign.bind_some_iff.mpr ⟨_,tab,Assign.bind_some_iff.mpr ⟨_,body,tail⟩⟩
    | succ n =>
      rw [tick] at first
      obtain ⟨a,tab,rest1⟩ := Assign.bind_some_iff.mp first
      obtain ⟨_,test,rest2⟩ := Assign.bind_some_iff.mp rest1
      obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp rest2
      cases done
      rw [resume] at tail ⊢
      obtain ⟨b,tab2,after⟩ := Assign.bind_some_iff.mp tail
      cases Option.some.inj (tab.symm.trans tab2)
      obtain ⟨v,body,finish⟩ := Assign.bind_some_iff.mp after
      refine Assign.bind_some_iff.mpr ⟨_,tab,Assign.bind_some_iff.mpr ⟨v,?_,finish⟩⟩
      rw [loop]
      exact Assign.bind_some_iff.mpr ⟨_,test,Assign.bind_some_iff.mpr ⟨_,hit,body⟩⟩

end JsProof.Test262.StringPatternValues.Parts
