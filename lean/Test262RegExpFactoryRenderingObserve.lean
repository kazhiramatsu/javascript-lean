import Test262RegExpFactoryRenderingDeclare

/-! Instrument the reads on the result. The null case checks three
independent accessors only after a successful source assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpFactoryRendering
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpDisplay (Render Original)
open RegExpReplacementRendering (compact grouped install validPair paired Pair)
open RegExpConstructor (raw ready protoKey sourceKey Converted Initialized)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)
open RegExpRecompile (Machine ReadsSource readsSource route scope)
open RegExpFlags (Flag)

structure Program where
  arg : Argument
  wanted : Text
  checks : Option (Bool × Bool × Bool)
  deriving Lean.ToExpr

def resultRef (a : Argument) (i : ObjectId) : Lookup := ⟨globalId,a.result,.object i⟩

def ctorRef (i : ObjectId) : Lookup := ⟨i,key "constructor",.object ctor⟩

def prefixReads (a : Argument) (i : ObjectId) (m : Machine) :=
  if a.call then (ctorRef i).check m.heap && RegExpModifier.ctorName.check m.heap else true

def expected (p : Program) (m : Machine) :=
  if p.arg.expectedRef then (savedRef p.wanted).check m.heap else Strings.allowed p.wanted

def front (p : Program) (i : ObjectId) (m : Machine) :=
  (resultRef p.arg i).check m.heap && (prefixReads p.arg i m &&
    (RegExpSource.native m.heap i && expected p m))

structure Before (p : Program) (i : ObjectId) (m : Machine) : Prop where
  target : (resultRef p.arg i).Read m.heap
  prior : p.arg.call = true → (ctorRef i).Read m.heap ∧ RegExpModifier.ctorName.Read m.heap
  read : ReadsSource m i p.arg.original
  right : p.arg.expectedRef = true → (savedRef p.wanted).Read m.heap

theorem observed (run : Prepared p.arg i m) (ok : front p i m = true) :
    Before p i m := by
  obtain ⟨_,_,_,_,_,_,slotEq⟩ := run
  obtain ⟨hit,others⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prefixOk,more⟩ := Bool.and_eq_true_iff.mp others
  obtain ⟨native,goal⟩ := Bool.and_eq_true_iff.mp more
  refine ⟨Lookup.read hit,?_,readsSource slotEq native,?_⟩
  · intro called
    rw [prefixReads,ite_eq_left called] at prefixOk
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp prefixOk
    exact ⟨Lookup.read left,Lookup.read right⟩
  · intro saved
    rw [expected,ite_eq_left saved] at goal
    exact Lookup.read goal

def testBit (a : Argument) (i : ObjectId) (m : Machine) (f : Flag) (b : Bool) :=
  route m i f && decide (a.flags.contains f.unit = b)

def Bit (a : Argument) (i : ObjectId) (m : Machine) (f : Flag) (b : Bool) :=
  Get (StringFlags.getter (scope i a.original)) m.heap i f.key (.object i) 3
    (.normal (.primitive (.flag b)),m.heap)

theorem bit (ok : testBit a i m f b = true) : Bit a i m f b := by
  obtain ⟨read,equal⟩ := Bool.and_eq_true_iff.mp ok
  have brand : StringFlags.original (scope i a.original) i = some a.flags := by
    unfold StringFlags.original scope
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [show (i == i) = true from Nat.beq_refl i]
    rfl
  rw [← of_decide_eq_true equal]
  exact StringFlags.flag brand f (search_iff.mpr (of_decide_eq_true read))

def after (p : Program) (i : ObjectId) (m : Machine) :=
  match p.checks with
  | none => true
  | some (x,y,z) => testBit p.arg i m .multiline x &&
    (testBit p.arg i m .global y && testBit p.arg i m .ignoreCase z)

def After (p : Program) (i : ObjectId) (m : Machine) : Prop :=
  match p.checks with
  | none => True
  | some (x,y,z) => Bit p.arg i m .multiline x ∧
    Bit p.arg i m .global y ∧ Bit p.arg i m .ignoreCase z

theorem observedFlags (ok : after p i m = true) : After p i m := by
  unfold after at ok
  unfold After
  cases eq : p.checks with
  | none => trivial
  | some triple =>
    obtain ⟨x,y,z⟩ := triple
    rw [eq] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨two,three⟩ := Bool.and_eq_true_iff.mp rest
    exact ⟨bit one,bit two,bit three⟩

end JsProof.Test262.RegExpFactoryRendering
