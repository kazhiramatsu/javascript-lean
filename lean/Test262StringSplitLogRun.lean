import Test262StringSplitLogEffects

/-! Observe the live log through Array.prototype.join. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)
open StringNormalArgument (joinOps)

def observe (p : Program) (i : ObjectId) (h : World) : Option World := do
  guard (resolve h (refs p.name i joinId "join"))
  let (.normal value,t) ← ArrayJoin.invoke joinOps h (.object i) (text p.glue) 3 | none
  guard (decide (value = p.expected))
  return t

def Joined (p : Program) (i : ObjectId) (h t : World) :=
  Resolved h (refs p.name i joinId "join") ∧
  ∃ n, ArrayJoin.Executes joinOps h (.object i) (text p.glue) (.normal p.expected,t) n

theorem joined (ok : observe p i h = some t) : Joined p i h t := by
  obtain ⟨_,seen,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ran,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next =>
    obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp b
    rw [of_decide_eq_true (GeneratorMeta.guarded eq)] at ran
    cases done
    obtain ⟨n,called,_⟩ := ArrayJoin.invoke_iff.mp ran
    exact ⟨resolved (GeneratorMeta.guarded seen),n,called⟩
  next => cases b

def run (p : Program) := do
  let (i,h) ← start p.name
  let (s,t) ← prepare i p h
  let w ← split p s t
  observe p i w

def Verified (p : Program) :=
  ∃ i h s t w out, Started p.name i h ∧ Prepared i p h s t ∧ Split p s t w ∧ Joined p i w out

def check (p : Program) := (run p).isSome

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some out =>
    obtain ⟨⟨i,h⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨s,t⟩,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨w,e,f⟩ := Assign.bind_some_iff.mp d
    have found := prepared c
    exact ⟨i,h,s,t,w,out,started a,found,executed found.names e,joined f⟩

end JsProof.Test262.StringSplitLog
