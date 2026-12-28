import Test262RegExpGridLoop

/-! The fresh realm is shared throughout the Script. Hoisting precedes
the leading tests and construction of the table precedes the loop. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGrid
open StringScripts (World)
open RegExpNameMatch (initial)

def run (p : Program) : Option World := do
  let h ← hoist initial p.names.all
  let u ← calls h p.introCalls
  let (a,v) ← beginLoop p u
  rows p a v 0 none p.pairs

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ h u a v t, Hoisted initial p.names.all h ∧ Called h p.introCalls u ∧
    Began p u a v ∧ Traversed p a v 0 none p.pairs t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨h,decl,rest⟩ := Objects.Assign.bind_some_iff.mp hit
    obtain ⟨u,head,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨⟨a,v⟩,setup,loop⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨h,u,a,v,t,hoisted decl,called head,began setup,traversed loop⟩

end JsProof.Test262.RegExpGrid
