import Test262BranchValueSequence

/-!
A successful reference-error test requires an abrupt completion of the first expression and an actual prototype walk in the fresh realm. Unsupported lookups cannot satisfy this test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchValue
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put realm)
open CompoundEnv (initial referenceError ctor)
open CompoundMissing (thrown unbound unbound_exact)
open ValueChoice (eval Runs eval_iff test)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def after := (thrown initial).2
def errorId := initial.nodes.length

/-- The exception is caught after the conditional's GetValue, not
after the unreachable diagnostic initializer. The catch binding is
local and the RHS of instanceof is the realm's ReferenceError. -/
def instanceTest (h : World) (e : V) : Option Bool := do
  let .object i := e | pure false
  let .object p ← ObjectBox.read h ctor (key "prototype") | none
  Objects.Lineage.contains h i p

theorem referenceShape :
    initial.node errorId = none ∧
    (thrown initial).1 = .throwValue (.object errorId) ∧
    ObjectBox.read after ctor (key "prototype") = some (.object (ctor+1)) ∧
    Objects.Reach after errorId (ctor+1) ∧
    instanceTest after (.object errorId) = some true ∧ after.extra = initial.extra := by
  have path : Objects.Lineage.contains after errorId (ctor+1) = some true := rfl
  exact ⟨rfl,rfl,rfl,(Objects.Lineage.contains_iff path).mp rfl,rfl,rfl⟩

structure Caught (strict : Bool) (b : Branch) : Prop where
  allocated : initial.node errorId = none
  first : Runs (read strict) b.tree initial (.throwValue (.object errorId),after)
  chain : Objects.Reach after errorId (ctor+1)
  passed : instanceTest after (.object errorId) = some true
  restored : after.extra = initial.extra

theorem caught_iff (strict : Bool) (b : Branch) :
    Caught strict b ↔ selected initial b = none := by
  constructor
  · intro ok; exact (error_iff strict initial b).mp ok.first
  · intro ok
    obtain ⟨fresh,_,_,path,matched,restored⟩ := referenceShape
    exact ⟨fresh,(error_iff strict initial b).mpr ok,path,matched,restored⟩

theorem Caught.demand {strict b} (ok : Caught strict b) :
    value initial b.condition = none ∨
      ∃ v, value initial b.condition = some v ∧
        value initial (if truthy v then b.yes else b.no) = none :=
  (demanded initial b).mp ((caught_iff strict b).mp ok)

def check : Program → Bool
  | .suite cs => observes cs && (run (seed cs) cs).isSome
  | .caught b _ _ _ => decide (selected initial b = none) &&
    decide (instanceTest after (.object errorId) = some true)

def Effects (strict : Bool) : Program → Prop
  | .suite cs => observes cs = true ∧ (∃ t, Series strict (seed cs) cs t) ∧
    ∀ v, result v cs = .undef
  | .caught b _ _ _ => Caught strict b

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  cases p with
  | suite cs =>
    rw [check,Bool.and_eq_true,Effects]
    constructor
    · rintro ⟨obs,ok⟩
      cases e : run (seed cs) cs with
      | none => rw [e] at ok; cases ok
      | some t =>
        refine ⟨obs,⟨t,(run_iff strict).mp e⟩,?_⟩
        intro v;rw [finish,obs];rfl
    · rintro ⟨obs,⟨t,e⟩,_⟩
      rw [(run_iff strict).mpr e]
      exact ⟨obs,rfl⟩
  | caught b _ _ _ =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Effects]
    exact ⟨fun ⟨ok,_⟩ => (caught_iff strict b).mpr ok,
      fun ok => ⟨(caught_iff strict b).mp ok,ok.passed⟩⟩

end JsProof.Test262.BranchValue
