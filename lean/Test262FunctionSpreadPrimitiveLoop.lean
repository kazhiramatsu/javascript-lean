import Test262FunctionSpreadPrimitiveFlow

/-! A dense array binds each iteration value in sequence. Every assertion must run once before the exhaustive final next. The abstract iterator fuel is derived from the actual number of entries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionSpreadPrimitive
open Objects
open Values (Datum Text)


open Iteration
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)

def start (xs : List Atom) : Option (Indexed.World Unit) := do
  let obj ← Arrays.literal (some 0) ((xs.map Atom.value).map some)
  return Indexed.start ⟨[{},obj],()⟩ 1 .value

def arrayOps : Indexed.Ops Unit := Indexed.plain ⟨0,0⟩

def visit (xs : List Atom) : Option (List V) := do
  let (vs,_) ← Indexed.collect arrayOps (xs.length+1) (← start xs)
  return vs

def Traversed (xs : List Atom) :=
  ∃ w t, start xs = some w ∧ Indexed.Collected arrayOps w (xs.map Atom.value) t

theorem traversed {xs} (ok : visit xs = some (xs.map Atom.value)) : Traversed xs := by
  unfold visit at ok
  obtain ⟨w,a,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,t⟩,b,r⟩ := Assign.bind_some_iff.mp r
  have e : vs = xs.map Atom.value := Option.some.inj r
  subst vs
  exact ⟨_,_,a,(Indexed.collected b).1⟩

inductive Loop (typeError : Bool) : List V → Prop
  | done : Loop typeError []
  | step {v vs} : typeError = true → Aborted v → Loop typeError vs → Loop typeError (v::vs)

theorem loop {xs : List Atom} {want} (ok : (xs.map Atom.value).all (fun v => caught v want) = true) :
    Loop want (xs.map Atom.value) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.map_cons,List.all_cons] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨expected,run⟩ := (caught_iff (primitive x) want).mp a
    exact .step expected run (ih b)

end JsProof.Test262.FunctionSpreadPrimitive
