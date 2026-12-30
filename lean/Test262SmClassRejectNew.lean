import Test262SmClassRejectRead

/-!
A primitive string cannot be constructed. Evaluate the argument list first, including Array() and the single next() call required by spread over an empty array. Keep these allocations through all three failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassReject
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

open Objects.Iteration

open SmSuperSpread (initial spread layout start)
open Objects.CallSequence (Constructed Constructors Collected Argument)

def arrayObject := GeneratorMeta.fn 1 "Array" 1 [GeneratorMeta.link 4 false]
def arrayRealm := (initial.allocate arrayObject).2
def empty := Arrays.build (some layout.array) 0 []
def withArray := (arrayRealm.allocate empty).2
def done := Indexed.finish layout (Indexed.stopped (start withArray 9))

def emptyArray (h : Store) : Option (Nat × Store) := do
  let .object proto ← Indexed.read h 8 (key "prototype") | none
  let a ← Arrays.construct (some proto) []
  pure (h.allocate a)

def expansion : Argument Unit := fun h => do
  let (a,t) ← emptyArray h
  let (vs,u) ← spread t a 0
  pure (.normal vs,u.heap)

structure EmptySpread : Prop where
  active : arrayRealm.node 8 = some arrayObject
  parent : Get deny arrayRealm 8 (key "prototype") (.object 8) 1 (.normal (.object 4),arrayRealm)
  result : Arrays.Constructs (some layout.array) [] (some empty)
  allocated : emptyArray arrayRealm = some (9,withArray)
  fresh : arrayRealm.node 9 = none
  own : withArray.node 9 = some empty
  complete : SmSuperSpread.Spread withArray 9 0 [] done.2
  arguments : Collected arrayRealm [] [expansion] (.normal [],done.2.heap)

theorem empty_spread : EmptySpread := by
  have read : emptyArray arrayRealm = some (9,withArray) := rfl
  have drain : spread withArray 9 0 = some ([],done.2) := rfl
  have expanded : expansion arrayRealm = some (.normal [],done.2.heap) := by
    unfold expansion;exact repack read (repack drain rfl)
  exact ⟨rfl,get_iff.mpr rfl,Arrays.construct_iff.mp rfl,read,rfl,rfl,SmSuperSpread.spread_iff.mp drain,
    .next expanded .done⟩

def string (s : Text) : CallSequence.Action Unit V := fun h => some (.normal (.primitive (.text s)),h)

def one (n : Nat) : Argument Unit :=
  CallSequence.single fun h => some (.normal (num n),h)

theorem invalid {h t args xs} (values : Collected h [] args (.normal xs,t))
    (s : Text) (ops : Constructors Unit) :
    Constructed ops h (string s) args (.typeError,t) :=
  .normal (x:=.primitive (.text s)) rfl
    (.normal (CallSequence.collect_iff.mpr values) (.blocked (fun _ eq => nomatch eq)))

structure Invalid (a b c : Text) (n : Nat) : Prop where
  effects : EmptySpread
  first : ∀ ops, Constructed ops arrayRealm (string a) [expansion] (.typeError,done.2.heap)
  second : ∀ ops, Constructed ops done.2.heap (string b) [] (.typeError,done.2.heap)
  third : ∀ ops, Constructed ops done.2.heap (string c) [one n] (.typeError,done.2.heap)

theorem strings (a b c n) : Invalid a b c n :=
  ⟨empty_spread,invalid empty_spread.arguments a,invalid .done b,
    invalid (.next (vs:=[num n]) rfl .done) c⟩

end JsProof.Test262.SmClassReject
