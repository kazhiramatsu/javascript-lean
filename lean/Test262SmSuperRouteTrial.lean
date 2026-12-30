import Test262SmSuperRouteHeritage

/-!
A fresh pair of local derived classes for each helper call. Recover both the superclass invocation and checked argument order from the executable run, along with prototype identity and receiver property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Proxies
open SmSuperDispatch (Form)

def input (h : Store) (n : Nat) : List V := [.object (fresh h),num n]

def matchesPrototype (h : Store) (i fn : Nat) :=
  match (h.node i).bind Object.prototype with
  | none => false
  | some p => SmSuperSpread.method h fn (key "prototype") p

def SamePrototype (h : Store) (i fn : Nat) :=
  ∃ p, (h.node i).bind Object.prototype = some p ∧
    Objects.Iteration.Indexed.read h fn (key "prototype") = some (.object p)

theorem same_iff {h i fn} : matchesPrototype h i fn = true ↔ SamePrototype h i fn := by
  unfold matchesPrototype
  constructor
  · intro ok
    cases found : (h.node i).bind Object.prototype with
    | none => rw [found] at ok;cases ok
    | some p => rw [found] at ok;exact ⟨p,found,SmSuperSpread.method_iff.mp ok⟩
  · rintro ⟨p,found,read⟩
    rw [found];exact SmSuperSpread.method_iff.mpr read

theorem SamePrototype.reads {h i fn} (ok : SamePrototype h i fn) (r : Boxing.Realm Unit) :
    ∃ p, Lineage.objectGet r h (.object i) = some (.normal (.object p),h) ∧
      Get deny h fn (key "prototype") (.object fn) h.nodes.length (.normal (.object p),h) := by
  obtain ⟨p,proto,read⟩ := ok
  obtain ⟨o,obj,equal⟩ := unpack proto
  refine ⟨p,?_,read_at read _⟩
  change Lineage.direct h i = _
  unfold Lineage.direct
  exact repack obj (by rw [equal];rfl)

def runTrial (r : Route) (h : Store) (form : Form) (n : Nat) : Option Store := do
  guard (extendsReady h r)
  let (i,t) ← r.build (child h r form) r.parent (input h n) (fresh h)
  guard (matchesPrototype t i (fresh h) && SmSuperOnce.observe t i SmSuperSpread.writes (flag true))
  pure t

structure Trial (r : Route) (h : Store) (form : Form) (n : Nat) (t : Store) : Prop where
  declared : extendsReady h r = true
  delivered : ∃ i, Performed (child h r form) (input h n) (fresh h) i t r ∧
    SamePrototype t i (fresh h) ∧ SmSuperOnce.Observed t i SmSuperSpread.writes (flag true)

theorem runTrial_iff {r h form n t} : runTrial r h form n = some t ↔ Trial r h form n t := by
  constructor
  · intro yes
    obtain ⟨_,yes,ok⟩ := unpack yes
    obtain ⟨⟨i,u⟩,step,ok⟩ := unpack ok
    obtain ⟨_,flags,last⟩ := unpack ok
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (guarded flags)
    cases last
    exact ⟨guarded yes,i,build_iff.mp step,same_iff.mp first,SmSuperOnce.observed_iff.mp second⟩
  · rintro ⟨declared,i,ran,first,second⟩
    refine repack (x:=()) ?_ (repack (build_iff.mpr ran) ?_)
    · rw [declared];rfl
    dsimp only
    refine repack (x:=()) ?_ rfl
    rw [same_iff.mpr first,SmSuperOnce.observed_iff.mpr second];rfl

theorem Trial.execution {r h form n t} (ok : Trial r h form n t) :
    ClassDefinition.Selected r.ops h (.object r.parent) (.normal r.parentPair,h) ∧
    ∃ i, SmSuperDispatch.Invoked (plan r (fresh h)) form (input h n) (fresh h)
      ⟨child h r form,none⟩ (.normal i,⟨t,SmSuperDispatch.binding form i⟩) ∧
      Validated r.expected (CallTarget.enter r.function (fresh h) (input h n) (some i)) ∧
      SamePrototype t i (fresh h) ∧ SmSuperOnce.Observed t i SmSuperSpread.writes (flag true) := by
  obtain ⟨i,ran,reads⟩ := ok.delivered
  exact ⟨selected ok.declared,i,SmSuperDispatch.forwards (resolved h r form)
    (build_iff.mpr ran) form,ran.arguments,reads⟩

def testBase (p : Program) (r : Route) (h : Store) : Option Store := do
  runTrial r (← runTrial r h .explicit p.explicit) .implicit p.implicit

def Tested (p : Program) (r : Route) (h t : Store) :=
  ∃ middle, Trial r h .explicit p.explicit middle ∧ Trial r middle .implicit p.implicit t

theorem tested_iff {p r h t} : testBase p r h = some t ↔ Tested p r h t := by
  constructor
  · intro ok
    obtain ⟨u,a,b⟩ := unpack ok
    exact ⟨u,runTrial_iff.mp a,runTrial_iff.mp b⟩
  · rintro ⟨_,a,b⟩
    exact repack (runTrial_iff.mpr a) (runTrial_iff.mpr b)

end JsProof.Test262.SmSuperRoute
