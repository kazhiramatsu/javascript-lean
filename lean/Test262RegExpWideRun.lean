import Test262RegExpWideNew

/-! Keep distinct Script var cells separately from intrinsic lookup
paths. There are no callbacks or computed global accesses in the
grammar. Each row stores and reads the newly constructed object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWide
open Objects
open PrimitiveHome (key)
open Values (Text)
open TopLevel (Env globalWrite)
open StringFlags (Realm)
open RegExpSweep (declare Declared declared Bound Written Read vacant vacant_bound)
open RegExpSetSite (observe Observed observed)

structure Row where
  name : String
  args : Args
  subject : Text
  expected : Bool
  deriving Lean.ToExpr

def Row.key (x : Row) := PrimitiveHome.key x.name
def Row.query (x : Row) := some (x.subject,x.expected)
abbrev Program := List Row

def execute (e : Env) (r : Realm) : Program → Option (Env × Realm)
  | [] => some (e,r)
  | c :: cs => do
    guard (vacant e c.key)
    let (p,i,u) ← construct r c.args
    let f := globalWrite e c.key (.object i)
    let h ← observe language p i u.heap c.query
    execute f {u with heap := h} cs

inductive Ran : Env → Realm → Program → Env → Realm → Prop where
  | done : Ran e r [] e r
  | next {c : Row} {u : Realm} :
      Bound e c.key .undef → Constructed r c.args p i u →
      Written e c.key (.object i) f → Read f c.key (.object i) →
      Observed language p i u.heap c.query h →
      Ran f {u with heap := h} cs g t → Ran e r (c :: cs) g t

theorem executed (ok : execute e r cs = some (g,t)) : Ran e r cs g t := by
  induction cs generalizing e r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨_,valid,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨p,i,u⟩,made,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨h,view,more⟩ := Assign.bind_some_iff.mp more
    unfold guard at valid
    split at valid
    next empty =>
      have cell := vacant_bound empty
      obtain ⟨assigned,later⟩ := cell.write (.object i)
      exact .next cell (constructed made) assigned later.read (observed view) (ih more)
    next => cases valid

def run (p : Program) := do
  let e ← declare (p.map Row.key) start
  execute e initial p

def Verified (p : Program) :=
  ∃ e g t, Declared (p.map Row.key) start e ∧ Ran e initial p g t

def check (p : Program) := (run p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok;cases ok
  | some result =>
    obtain ⟨g,t⟩ := result
    obtain ⟨e,scope,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨e,g,t,declared scope,executed done⟩

end JsProof.Test262.RegExpWide
