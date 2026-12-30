import Test262SmTargetMethodsRead

/-!
MethodDefinitionEvaluation with an accessor pair. The getter and setter descriptors are partial and are defined successively on the same key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Properties (Applied Fields define define_iff)
open GeneratorMeta (fn)

def method (f : Nat) (e : Bool) : Descriptor := .data (.object f) true e true
def getFields (f : Nat) (e : Bool) : Fields :=
  { getter := some (some (f+1)), enumerable := some e, configurable := some true }
def setFields (f : Nat) (e : Bool) : Fields :=
  { setter := some (some (f+2)), enumerable := some e, configurable := some true }
def paired (f : Nat) (e : Bool) : Descriptor := .accessor (some (f+1)) (some (f+2)) e true

def install (o : Object) (m : Members) (f : Nat) (e : Bool) : Option Object := do
  let t ← define o (key m.method) (.full (method f e))
  let w ← define t (key m.accessor) (getFields f e)
  let z ← define w (key m.accessor) (setFields f e)
  guard (z.own (key m.method) = some (method f e))
  guard (z.own (key m.accessor) = some (paired f e))
  pure z

structure Installed (o : Object) (m : Members) (f : Nat) (e : Bool) (z : Object) : Prop where
  steps : ∃ t w, Applied o (key m.method) (.full (method f e)) t ∧
    Applied t (key m.accessor) (getFields f e) w ∧ Applied w (key m.accessor) (setFields f e) z
  member : z.own (key m.method) = some (method f e)
  access : z.own (key m.accessor) = some (paired f e)

theorem passed {p : Prop} [Decidable p] (valid : p) : (guard p : Option Unit) = some () := by
  unfold guard
  rw [ite_eq_left valid]
  rfl

theorem install_iff {o m f e z} : install o m f e = some z ↔ Installed o m f e z := by
  constructor
  · intro ok
    obtain ⟨t,first,ok⟩ := unpack ok
    obtain ⟨w,get,ok⟩ := unpack ok
    obtain ⟨u,set,ok⟩ := unpack ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨_,_,define_iff.mp first,define_iff.mp get,define_iff.mp set⟩,ScopeEval.allowed a,ScopeEval.allowed b⟩
  · rintro ⟨⟨t,w,first,get,set⟩,a,b⟩
    exact repack (define_iff.mpr first) (repack (define_iff.mpr get) (repack (define_iff.mpr set)
      (repack (passed a) (repack (passed b) rfl))))

theorem Installed.preserved {o m f e z} (ok : Installed o m f e z)
    (a : k ≠ key m.method) (b : k ≠ key m.accessor) : z.own k = o.own k := by
  obtain ⟨t,w,first,get,set⟩ := ok.steps
  rw [set.frame.2.2 k b,get.frame.2.2 k b,first.frame.2.2 k a]

theorem Installed.link {o m f e z} (ok : Installed o m f e z) : z.prototype = o.prototype := by
  obtain ⟨t,w,first,get,set⟩ := ok.steps
  exact set.frame.1.trans (get.frame.1.trans first.frame.1)

def methods (m : Members) := [fn 1 m.method 1,fn 1 ("get " ++ m.accessor) 0,fn 1 ("set " ++ m.accessor) 1]

structure Functions (m : Members) (f : Nat) (h : Store) : Prop where
  ordinary : h.node f = some (fn 1 m.method 1)
  getter : h.node (f+1) = some (fn 1 ("get " ++ m.accessor) 0)
  setter : h.node (f+2) = some (fn 1 ("set " ++ m.accessor) 1)

theorem Functions.kept {m f h} (ok : Functions m f h) (o : Object) :
    Functions m f (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.ordinary _,Heap.allocate_preserves ok.getter _,
    Heap.allocate_preserves ok.setter _⟩

end JsProof.Test262.SmTargetMethods
