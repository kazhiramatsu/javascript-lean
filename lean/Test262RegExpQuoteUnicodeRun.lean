import Test262RegExpQuoteUnicodeTest
import ObjectGlobalVarWrite

/-! The global var is declared once. Each assignment resolves
the same target before evaluating a fresh receiver and replaces
exactly the previous value. The prior heap carries all allocations
from earlier calls and all assertions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuoteUnicode
open Objects
open RegExpNameCreate (Source)
open RegExpQuotation (Admitted Same)
open RegExpQuote (Row initial original origin Origin formed Evaluated evaluated)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open StringScripts (World getter)

structure Group where
  literal : Source
  rows : List Row
  deriving Lean.ToExpr

structure Program where
  name : String
  groups : List Group
  deriving Lean.ToExpr

def binding (h : World) (name : String) :=
  (h.node globalId).bind (·.own (key name))

def one (name : String) (old : Objects.Value) (h : World) (g : Group) :
    Option (ObjectId × World) := do
  if binding h name = some (TopLevel.varProperty old) then
    let (p,t) ← origin family g.literal h
    if witness (original g.literal) p then
      let (i,b) := t.allocate StringFlags.literal
      let v ← GlobalVar.write globalId b (key name) old (.object i)
      let u ← run name p i v g.rows
      return (i,u)
    else none
  else none

def Done (name : String) (old : Objects.Value) (h : World) (g : Group) (i : ObjectId) (u : World) :=
  binding h name = some (TopLevel.varProperty old) ∧
  ∃ p t v, Origin family g.literal h p t ∧ Admitted Same reference (original g.literal) p p ∧
    i = t.nodes.length ∧
    (∀ strict, GlobalVar.Assigned globalId getter strict (t.allocate StringFlags.literal).2
      (key name) old (.object i) v) ∧
    ∀ m q, Admitted Same m (original g.literal) p q →
      Evaluated family m (original g.literal) q t ∧ Tests name q i v g.rows u

theorem done (ok : one name old h g = some (i,u)) : Done name old h g i u := by
  unfold one at ok
  split at ok
  next before =>
    obtain ⟨⟨p,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next matchCode =>
      obtain ⟨v,update,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,tested,finish⟩ := Assign.bind_some_iff.mp rest
      cases finish
      exact ⟨before,p,t,v,formed made,example_exists matchCode,rfl,GlobalVar.assigned getter update,
        fun _ _ a => ⟨evaluated (formed made) a,tests tested a.agrees⟩⟩
    next => cases rest
  next => cases ok

def execute (name : String) : Objects.Value → World → List Group → Option World
  | _,h,[] => some h
  | old,h,g::gs => do
    let (i,u) ← one name old h g
    execute name (.object i) u gs

inductive Trace (name : String) : Objects.Value → World → List Group → World → Prop
  | done : Trace name old h [] h
  | next : Done name old h g i u → Trace name (.object i) u gs t → Trace name old h (g::gs) t

theorem trace (ok : execute name old h gs = some t) : Trace name old h gs t := by
  induction gs generalizing old h with
  | nil => cases ok;exact .done
  | cons g gs ih =>
    rw [execute] at ok
    obtain ⟨⟨_,_⟩,found,more⟩ := Assign.bind_some_iff.mp ok
    exact .next (done found) (ih more)

def start (p : Program) := do
  let h ← GlobalVar.introduce globalId initial (key p.name)
  execute p.name .undef h p.groups

def check (p : Program) := (start p).isSome

def Verified (p : Program) :=
  ∃ h t, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.name) h) ∧
    Trace p.name .undef h p.groups t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases run : start p with
  | none => rw [run] at ok;cases ok
  | some t =>
    obtain ⟨h,decl,rest⟩ := Assign.bind_some_iff.mp run
    exact ⟨h,t,GlobalVar.introduced decl,trace rest⟩

end JsProof.Test262.RegExpQuoteUnicode
