import Test262RegExpSplitForeignObserve

/-! The witness for an accepted Script includes an actual invocation
of the generated function. Selecting the constructor without running
its body cannot discharge the proof. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitForeign
open Objects
open StringScripts (World)
open RegExpMatch (resolve Resolved resolved)

structure Program where
  input : Input
  original : RegExpParts.Literal
  other : Bool
  deriving Lean.ToExpr

def executeScript (p : Program) : Option World := do
  let (f,h) ← create p.input
  let (i,t) ← setup p.original h f
  if resolve t (RegExpProtocol.Kind.split.path i) then
    let (.normal _,u) ← RegExpSplit.run (f.ops i p.original) t (.object i) .undef .undef | none
    if inspect u p.input.shared p.other then return u else none
  else none

def check (p : Program) := (executeScript p).isSome

def Invoked (f : Closure) := ∃ h m t, Constructed f h f.fn m t

theorem invoked {f : Closure}
    (ran : RegExpSplit.Applied (f.ops i p) h (.object i) .undef .undef (.normal v,t)) :
    Invoked f := by
  obtain ⟨rx,_,_,_,_,_,_,flag,n,m,u,_,_,_,_,_,_,_,hit,_⟩ := RegExpSplit.origin ran
  have made := constructed (f := f) (i := rx) (flags := RegExpSplit.sticky flag) hit
  obtain ⟨_,body⟩ := made
  exact ⟨n,m,u,rfl,body⟩

def Verified (p : Program) :=
  ∃ f h i t v u, Created p.input f h ∧ Ready p.original h f i t ∧
    Resolved t (RegExpProtocol.Kind.split.path i) ∧
    RegExpSplit.Applied (f.ops i p.original) t (.object i) .undef .undef (.normal v,u) ∧
    Invoked f ∧ Observed u p.input.shared p.other

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : executeScript p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    rw [executeScript] at hit
    obtain ⟨⟨f,h⟩,made,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,t⟩,built,rest⟩ := Assign.bind_some_iff.mp rest
    dsimp only at rest
    split at rest
    next path =>
      obtain ⟨⟨c,w⟩,run,finish⟩ := Assign.bind_some_iff.mp rest
      cases c with
      | typeError | throwValue => cases finish
      | normal v =>
        change (if inspect w p.input.shared p.other then some w else none) = some u at finish
        split at finish
        next good =>
          cases finish
          have ran := RegExpSplit.run_iff.mp run
          exact ⟨f,h,i,t,v,u,created made,ready built,resolved path,ran,invoked ran,observed good⟩
        next => cases finish
    next => cases rest

end JsProof.Test262.RegExpSplitForeign
