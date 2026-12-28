import Test262RegExpUnicodeExecEntry

/-! Reusable execution with assertions after the final lastIndex
write. All ordinary candidates are interpreted under ECMA-262 (2025). -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeExec
open Objects
open Values (Text)
open StringScripts (World)
open RegExpCursor (Context Setup create prepare Prepared prepared)
open RegExpUnicode (Edition)

structure Program where
  source : RegExpSyntax.Literal
  setup : Setup
  input : Text
  goals : List Goal
  deriving Lean.ToExpr

def defineId := RegExpItems.initial.nodes.length

def initial : World :=
  let h := RegExpItems.initial
  let obj := (h.node RegExpItems.objId).getD {}
  let step := h.setNode RegExpItems.objId
    (obj.put (PrimitiveHome.key "defineProperty") (BoxedBrand.link defineId))
  (step.allocate (StringScripts.proto RegExpIterator.functionPrototype)).2

def path : Setup → List RegExpMatch.Lookup
  | .lock => [⟨RegExpIterator.globalId,PrimitiveHome.key "Object",.object RegExpItems.objId⟩,
      ⟨RegExpItems.objId,PrimitiveHome.key "defineProperty",.object defineId⟩]
  | _ => []

theorem installed : RegExpMatch.Resolved initial (path .lock) ∧
    RegExpMatch.Resolved initial RegExpItems.brandPath := ⟨RegExpMatch.resolved rfl,RegExpMatch.resolved rfl⟩

def arm (h : World) (i : ObjectId) (op : Setup) :=
  if RegExpMatch.resolve h (path op) then prepare h i op else none

theorem armed (ok : arm h i op = some t) :
    RegExpMatch.Resolved h (path op) ∧ Prepared h i op t := by
  unfold arm at ok
  split at ok
  next yes => exact ⟨RegExpMatch.resolved yes,prepared ok⟩
  next => cases ok

def execute (book : Edition) (c : Context) (h : World) (p : Program) : Option World := do
  let u ← arm h c.id p.setup
  let (result,t) ← invoke book c u p.input
  if p.goals.all (inspect c.id t result) then some t else none

def Checked (book : Edition) (c : Context) (h : World) (p : Program) (t : World) :=
  ∃ u result, (RegExpMatch.Resolved h (path p.setup) ∧ Prepared h c.id p.setup u) ∧
    Invoked book c u p.input (result,t) ∧ ∀ g ∈ p.goals, Observed c.id t result g

theorem checked (ok : execute book c h p = some t) : Checked book c h p t := by
  obtain ⟨u,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,w⟩,run,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    cases done
    have hit := invoked run
    exact ⟨u,v,armed setup,hit,every (allocation hit.2) yes⟩
  next => cases done

def check (p : Program) :=
  let (c,h) := create p.source initial
  (execute .ecma2025 c h p).isSome

def Verified (p : Program) :=
  let (c,h) := create p.source initial
  ∃ t, Checked .ecma2025 c h p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  unfold Verified
  cases entry : create p.source initial with
  | mk c h =>
    rw [entry] at ok
    dsimp only at ok
    cases hit : execute .ecma2025 c h p with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨t,checked hit⟩

end JsProof.Test262.RegExpUnicodeExec
