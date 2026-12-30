import Test262StringSplitInputsArrays

/-! Successive direct calls operate on the same var and extending heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)

def execute (p : Program) : World → List Row → Option World
  | h,[] => some h
  | h,r::rest => do
    let (xs,w) ← call p r h
    let t ← observe p r w xs
    execute p t rest

inductive Ran (p : Program) : World → List Row → World → Prop where
  | done : Ran p h [] h
  | next : Called p r h xs w → Compared p r w xs u → Ran p u rest t → Ran p h (r::rest) t

theorem ran (ok : execute p h rows = some t) : Ran p h rows t := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rows ih =>
    rw [execute] at ok
    obtain ⟨⟨xs,w⟩,call,a⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,seen,tail⟩ := Assign.bind_some_iff.mp a
    exact .next (called call) (compared seen) (ih tail)

def run (p : Program) : Option World := do
  execute p (← start p) p.rows

def check (p : Program) := !p.rows.isEmpty && (run p).isSome

def Verified (p : Program) :=
  (!p.rows.isEmpty) = true ∧ ∃ h t, Started p h ∧ Ran p h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨nonempty,seen⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : run p with
  | none => rw [hit] at seen;cases seen
  | some t =>
    obtain ⟨h,declared,exec⟩ := Assign.bind_some_iff.mp hit
    exact ⟨nonempty,h,t,started declared,ran exec⟩

end JsProof.Test262.StringSplitInputs
