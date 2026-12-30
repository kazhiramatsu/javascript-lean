import Test262StringProtocolOverrideInherited

/-! A string-pattern fallback is valid only for match and search.
The second call uses Invoke on the newly constructed RegExp. The
successful dispatch inversion yields the exact Get followed by Call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)

def permitted : RegExpProtocol.Kind → Bool
  | .matches | .search => true
  | _ => false

def inherited (p : Program) (x : Follow) (h : World) : Option World := do
  guard (permitted p.kind)
  let (f,t) ← patch p x h
  let a := x.round.action
  let u ← method (site p.kind) t (text a.subject)
  let (i,r) ← make p.kind a x.pattern u
  let (v,w) ← send p.kind ⟨p.counter,x.round.body,i,f⟩ a r
  let z ← observe p.counter a.observe w v
  restore p.kind z x.saved

def Invoked (p : Program) (x : Follow) (r : World) (i f : ObjectId)
    (v : Objects.Value) (u : World) :=
  ∃ middle, Get getter r i p.kind.key (.object i) 3 (.normal (.object f),middle) ∧
    Called ⟨p.counter,x.round.body,i,f⟩ middle (.object f) (.object i)
      [text x.round.action.subject] (.normal v,u)

theorem invoked (yes : permitted p.kind = true)
    (ok : Sent p.kind ⟨p.counter,x.round.body,i,f⟩ x.round.action r v u) :
    Invoked p x r i f v u := by
  have args : (input p.kind x.round.action (.object i)).actuals =
      [text x.round.action.subject] := by
    cases k : p.kind <;> rw [k] at yes <;> first | rfl | cases yes
  obtain ⟨_,lookup,exec⟩ := dispatched ok
  rw [args] at exec
  exact ⟨_,lookup,exec⟩

def Inherited (p : Program) (x : Follow) (h z : World) :=
  permitted p.kind = true ∧
  ∃ f t u i r v w a, Patched p x h f t ∧
    StringMethodLoan.Resolved (site p.kind) t (text x.round.action.subject) u ∧
    Made p.kind x.round.action x.pattern u i r ∧ Invoked p x r i f v w ∧
    Observed p.counter x.round.action.observe w v a ∧ Restored p.kind a x.saved z

theorem inherited_ok (ok : inherited p x h = some z) : Inherited p x h z := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨⟨_,_⟩,g,j⟩ := Assign.bind_some_iff.mp f
  obtain ⟨⟨_,_⟩,k,l⟩ := Assign.bind_some_iff.mp j
  obtain ⟨_,m,n⟩ := Assign.bind_some_iff.mp l
  have yes := GeneratorMeta.guarded a
  exact ⟨yes,_,_,_,_,_,_,_,_,patched c,found e,made g,
    invoked (p := p) (x := x) yes (sent k),observed m,restored n⟩

def run (p : Program) : Option World := do
  let (i,h) ← setup p
  let t ← direct p i h
  match p.second with
  | none => some t
  | some x => inherited p x t

def Verified (p : Program) :=
  ∃ i h t, Ready p i h ∧ Direct p i h t ∧ ∀ x, p.second = some x → ∃ z, Inherited p x t z

def check (p : Program) := (run p).isSome

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    refine ⟨_,_,_,ready a,direct_ok c,fun x eq => ?_⟩
    rw [eq] at d
    exact ⟨_,inherited_ok d⟩

end JsProof.Test262.StringProtocolOverride
