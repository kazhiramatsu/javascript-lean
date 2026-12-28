import Test262RegExpItemsCheck

/-! The same ordinary match operation is used for a fresh literal and
for a previously stored literal with an explicit lastIndex setup.
Assertions are evaluated only after matching. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpItems
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpCursor (Context Setup create prepare Prepared prepared)
open RegExpMatch (Resolved resolve resolved)
open RegExpArrayResult (Driver Classified)

def driver (c : Context) (flags : Text) : Driver State where
  native := {RegExpSteps.ops with getter := StringFlags.getter {slots := [(c.id,flags)]}}
  slots := c.slots
  exec := StringMatchIterator.builtinExec
  flagsGetter := StringFlags.accessor
  budget := fun s => s.length + 3

structure Program where
  source : RegExpSyntax.Literal
  setup : Setup
  subject : Text
  goals : List Goal
  deriving Lean.ToExpr

def start (p : Program) := create p.source initial
def path (c : Context) := RegExpProtocol.Kind.matches.path c.id
def input (p : Program) := Objects.Value.primitive (.text p.subject)

def run (p : Program) : Option (ObjectId × World) := do
  let (c,h) := start p
  let u ← prepare h c.id p.setup
  if resolve u (path c) then
    let (j,t) ← RegExpArrayResult.run (driver c p.source.flags) u c.id (input p)
    let _ ← t.node j
    return (j,t)
  else none

def Returned (p : Program) (j : ObjectId) (t : World) :=
  let (c,h) := start p
  ∃ u, Prepared h c.id p.setup u ∧ Resolved u (path c) ∧
    Objects.RegExpMatches.Executed (driver c p.source.flags).ops u (.object c.id)
      (input p) (.normal (.object j),t) ∧ Classified 1 j t

theorem returned (ok : run p = some (j,t)) : Returned p j t := by
  unfold run at ok
  unfold Returned
  generalize start p = site at ok ⊢
  obtain ⟨c,h⟩ := site
  obtain ⟨u,prep,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next found =>
    obtain ⟨⟨i,v⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,hit,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨trace,origin⟩ := RegExpArrayResult.success called
    exact ⟨u,prepared prep,resolved found,trace,RegExpArrayResult.classify origin hit⟩
  next => cases rest

def check (p : Program) := match run p with
  | some (i,h) => p.goals.all (inspect h i)
  | none => false

def Verified (p : Program) :=
  ∃ i h, Returned p i h ∧ ∀ g ∈ p.goals, Observed h i g

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next i h hit =>
    have valid := returned hit
    refine ⟨i,h,valid,every ?_ ok⟩
    unfold Returned at valid
    generalize start p = site at valid
    cases site
    obtain ⟨_,_,_,_,made⟩ := valid
    exact made
  next => cases ok

end JsProof.Test262.RegExpItems
