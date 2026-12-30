import Test262RegExpArrayWatcherObserve

/-! Carry the complete changed realm through the observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

def observed (p : Program) (b : Bool) := binding p.setup.names.flag (flagValue b)

def run (p : Program) : Option World := do
  let h ← start p.setup
  let u ← install p.setup h
  guard ((observed p p.first).check u)
  let (i,v) ← invoke u p.subject
  let w ← place v p.setup.names.answer (.object i)
  guard ((observed p p.second).check w)
  guard (inspect p i w)
  let (j,t) ← mirror p.setup w
  guard (resolve t (fields p j))
  let out ← inheritValue p t
  guard ((observed p p.last).check out)
  return out

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ h u i v w j t out, Started p.setup h ∧ Installed p.setup h u ∧
    (observed p p.first).Read u ∧ Matched u p.subject i v ∧
    Placed v p.setup.names.answer (.object i) w ∧
    (observed p p.second).Read w ∧ Inspected p i w ∧ Mirrored p.setup w j t ∧
    Resolved t (fields p j) ∧ Inherited p t out ∧ (observed p p.last).Read out

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases seen : run p with
  | none => rw [seen] at ok;cases ok
  | some out =>
    obtain ⟨h,a,b⟩ := Assign.bind_some_iff.mp seen
    obtain ⟨u,c,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,d,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨⟨i,v⟩,e,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨w,f,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,g,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,k,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨⟨j,t⟩,m,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,q,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨r,l,b⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,z,_⟩ := Assign.bind_some_iff.mp b
    exact ⟨h,u,i,v,w,j,t,r,started a,installed c,Lookup.read (GeneratorMeta.guarded d),
      matched e,placed f,Lookup.read (GeneratorMeta.guarded g),inspected (GeneratorMeta.guarded k),
      mirrored m,resolved (GeneratorMeta.guarded q),inherited l,Lookup.read (GeneratorMeta.guarded z)⟩

end JsProof.Test262.RegExpArrayWatcher
