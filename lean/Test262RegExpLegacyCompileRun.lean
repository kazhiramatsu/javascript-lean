import ObjectFunctionDispatch
import Test262RegExpLegacyCompileWorld

/-! Method lookup and brand checks share the same memory. A failed
check returns the calling builtin's realm of TypeError and its input
memory. Only the third cross-realm Script call is locally enabled. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyCompile
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open Objects.RegExpRecompile (reset reset_write positiveZero Finished)
open Objects.RegExpExec (lastKey)
open PrimitiveHome (key)

inductive Site where
  | home | away
  deriving DecidableEq, Repr, Lean.ToExpr

def Site.tag : Site → Nat | .home => 0 | .away => 1
def Site.method : Site → Nat | .home => 8 | .away => 11
def Site.error : Site → Nat | .home => 12 | .away => 13
def Site.parent : Site → Nat | .home => 1 | .away => 5

structure Invoke (x : Image) (base fuel receiver : Nat) (s : Site)
    (result : Objects.RegExpRecompile.Reply RegExpCell.Rule (State Unit)) : Prop where
  lookup : Get runtime.call x.m.heap base (key "compile") (.object base) fuel
    (.normal (.object s.method),x.m.heap)
  builtin : x.m.heap.node s.method = some (bare s.parent)
  errorConstructor : x.m.heap.node s.error = some (bare s.parent)
  applied : LegacyCompiled runtime s.tag x.brands x.m (.object receiver) .undef .undef result

theorem home_borrowed : Invoke two 3 1 one.next .home (.typeError,two.m) :=
  ⟨get_iff.mpr rfl,rfl,rfl,.otherRealm (i := one.next) (b := ⟨1,true⟩) rfl rfl (by decide)⟩

theorem away_borrowed : Invoke two 7 1 root.next .away (.typeError,two.m) :=
  ⟨get_iff.mpr rfl,rfl,rfl,.otherRealm (i := root.next) (b := ⟨0,true⟩) rfl rfl (by decide)⟩

theorem derived_method : Invoke derived parent.next 3 parent.next .home (.typeError,derived.m) :=
  ⟨get_iff.mpr rfl,rfl,rfl,.disabled (i := parent.next) rfl rfl⟩

theorem derived_borrowed : Invoke derived 3 1 parent.next .home (.typeError,derived.m) :=
  ⟨get_iff.mpr rfl,rfl,rfl,.disabled (i := parent.next) rfl rfl⟩

def finalMemory :=
  two.m.install one.next empty (two.m.heap.setNode one.next (reset (reset (raw 7))))

theorem same_realm : Invoke two one.next 2 one.next .away (.returned one.next,finalMemory) := by
  have wrote := reset_write runtime.call new_foreign.object
    (show (reset (raw 7)).own lastKey = some (.data positiveZero true false false) from rfl)
  refine ⟨get_iff.mpr rfl,rfl,rfl,.localReceiver (i := one.next) rfl rfl (.branded rfl ?_)⟩
  exact .convert rfl (.normal rfl (.normal rfl (.valid valid ⟨_,_,wrote,rfl⟩)))

theorem same_result :
    finalMemory.slots one.next = some empty ∧
    finalMemory.slots root.next = two.m.slots root.next ∧
    Get runtime.call finalMemory.heap one.next lastKey (.object one.next) 1
      (.normal positiveZero,finalMemory.heap) :=
  ⟨rfl,rfl,get_iff.mpr rfl⟩

def errorProjection (x : Image) (s : Site) : FunctionDispatch.Invoke (State Unit) :=
  fun h _ receiver args => do
    let [] := args | none
    let (.typeError,m) ← RegExpLegacyAccess.compile runtime s.tag x.brands
      {x.m with heap := h} receiver .undef .undef | none
    return (Completion.typeError (A := V),m.heap)

def Borrowed (x : Image) (receiver : Nat) (s : Site) :=
  ∀ read : FunctionDispatch.ListFrom (State Unit),
    FunctionDispatch.run (fun _ i => decide (i = s.method)) read (errorProjection x s)
      x.m.heap (.object receiver) (.call []) (.object s.method) =
      some (.typeError,x.m.heap)

theorem via_call {x base fuel receiver s}
    (callable : Invoke x base fuel receiver s (.typeError,x.m)) : Borrowed x receiver s := by
  intro read
  rw [FunctionDispatch.nullish (decide_eq_true rfl) (.inr (.inr rfl))]
  change (do
    let (.typeError,m) ← RegExpLegacyAccess.compile runtime s.tag x.brands x.m
      (.object receiver) .undef .undef | none
    return (Completion.typeError (A := V),m.heap)) = _
  rw [compile_iff.mpr callable.applied]
  rfl

inductive Form where
  | foreign | derived
  deriving DecidableEq, Repr, Lean.ToExpr

inductive ErrorClass where
  | home | away | range
  deriving DecidableEq, Repr, Lean.ToExpr

def ErrorClass.id : ErrorClass → Nat
  | .home => Site.home.error
  | .away => Site.away.error
  | .range => 14

structure Program where
  form : Form
  first : ErrorClass
  second : ErrorClass
  same : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.next (p : Program) : Site :=
  match p.form with | .foreign => .away | .derived => .home

def check (p : Program) :=
  decide (p.first.id = Site.home.error) && decide (p.second.id = p.next.error) && p.same

def Ran : Form → Prop
  | .foreign =>
    Created root one 0 0 0 3 ∧ Created one two 1 4 4 7 ∧ root.next ≠ one.next ∧
    Invoke two 3 1 one.next .home (.typeError,two.m) ∧
    Invoke two 7 1 root.next .away (.typeError,two.m) ∧
    Borrowed two one.next .home ∧ Borrowed two root.next .away ∧
    Invoke two one.next 2 one.next .away (.returned one.next,finalMemory) ∧
    finalMemory.slots one.next = some empty ∧
    finalMemory.slots root.next = two.m.slots root.next ∧
    Get runtime.call finalMemory.heap one.next lastKey (.object one.next) 1
      (.normal positiveZero,finalMemory.heap)
  | .derived =>
    ClassDefinition.Selected (heritage convert) realm (.object 0) (.normal ⟨0,some 3⟩,realm) ∧
    Created parent derived 0 0 childId (childId+1) ∧
    Invoke derived parent.next 3 parent.next .home (.typeError,derived.m) ∧
    Invoke derived 3 1 parent.next .home (.typeError,derived.m) ∧
    Borrowed derived parent.next .home

def Verified (p : Program) :=
  p.first.id = Site.home.error ∧ p.second.id = p.next.error ∧ p.same = true ∧ Ran p.form

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨both,same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨of_decide_eq_true first,of_decide_eq_true second,same,?_⟩
  cases p.form with
  | foreign => exact ⟨new_local,new_foreign,by decide,home_borrowed,away_borrowed,
      via_call home_borrowed,via_call away_borrowed,same_realm,same_result⟩
  | derived => exact ⟨heritage_step.1,new_derived,derived_method,derived_borrowed,via_call derived_borrowed⟩

end JsProof.Test262.RegExpLegacyCompile
