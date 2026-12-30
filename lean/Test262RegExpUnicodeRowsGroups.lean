import Test262RegExpUnicodeRowsEntry

/-! Reuse one literal for all calls of a synchronous helper, including
each resulting array allocation. No object reference crosses groups.
The groups share only the pristine standard intrinsics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpUnicodeRows
open Objects
open Values (Text)
open RegExpCursor (Context create)
open RegExpUnicodeExec (invoke invoked Invoked Result inspect Observed)
open StringScripts (World)

def calls (c : Context) (h : World) : List Query → Option World
  | [] => some h
  | q :: qs => do
    let t ← step c h q
    calls c t qs

inductive Calls (c : Context) : World → List Query → World → Prop where
  | done : Calls c h [] h
  | more : Checked c h q u → Calls c u qs t → Calls c h (q :: qs) t

theorem called (ok : calls c h qs = some t) : Calls c h qs t := by
  induction qs generalizing h with
  | nil => cases ok; exact .done
  | cons q qs ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (checked first) (ih rest)

def initial := RegExpUnicodeExec.initial

def execute (g : Group) : Option World := do
  let code ← compile g.source
  let (c,h) := create ⟨code,[117]⟩ initial
  calls c h g.queries

def Group.check (g : Group) := (execute g).isSome

def Group.Passed (g : Group) :=
  ∃ code, Compiled g.source code ∧
    let (c,h) := create ⟨code,[117]⟩ initial
    initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧ c.code = code ∧
      ∃ t, Calls c h g.queries t

theorem passed {g : Group} (ok : g.check = true) : g.Passed := by
  unfold Group.check at ok
  cases hit : execute g with
  | none => rw [hit] at ok; cases ok
  | some t =>
    obtain ⟨code,form,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨fresh,node,codeEq⟩ := RegExpCursor.allocated ⟨code,[117]⟩ initial
    exact ⟨code,compiled form,fresh,node,codeEq,t,called rest⟩

abbrev Program := List Group

def check (p : Program) := p.all Group.check
def Verified (p : Program) := ∀ g ∈ p, g.Passed

theorem verified (ok : check p = true) : Verified p := by
  induction p with
  | nil => intro _ no; cases no
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x member
    cases member with
    | head => exact passed head
    | tail _ prior => exact ih tail x prior

end JsProof.Test262.RegExpUnicodeRows
