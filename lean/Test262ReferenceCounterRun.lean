import Test262ReferenceCounterCall

/-!
A failed conditional runs the supplied continuation. The checker is equivalent to the full heap and activation trace with every failure branch skipped, including all failure-message effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ReferenceUpdate (lexical op)
open Compound.ArithmeticNumber (sum)
open FunctionReturn (enter Frame)
open ArrayCallback (bindThis BindsThis bindThis_iff)

open ReferenceVoid (branch Branch)
open VariableHoist (populate)

def fname := "addFirst2Second"
def firstFrame :=
  let h := ReferenceVoid.install (start []) fname 2
  h.setNode 0 (populate false (global.put (key fname) (cell (.object 5))) [key "n",key "m"])

def after :=
  let g := global.put (key fname) (cell (.object 5))
  firstFrame.setNode 0 ((g.put (key "n") (cell (num 1))).put (key "m") (cell (num 1)))

def initLocals (strict : Bool) : Option World := do
  let h ← put "n" (constant (num 1)) firstFrame strict
  put "m" (ReferenceDelete.fetch strict "n") h strict

def applyLocals (strict : Bool) (h : World) : Option (V × Frame × World) := do
  let (.object 5,t) ← read fname strict h | none
  guard (t.node 5 = some (fn 3 fname 2 [link 4 true]))
  let (a,t) ← read "n" strict t
  let (b,t) ← read "m" strict t
  let (receiver,t) ← bindThis rejectBox 0 strict t .undef
  let f ← parameters strict a b
  pure (receiver,f,t)

def finalFrame (strict : Bool) :=
  (enter strict ["first","second"] [num 1,num 1]).assign "first" (num 2)

theorem local_effect (strict) :
    initLocals strict = some after ∧
    applyLocals strict after =
      some ((if strict then .undef else .object 0),finalFrame strict,after) ∧
    (finalFrame strict).get "first" = some (num 2) ∧
    (finalFrame strict).get "second" = some (num 1) ∧
    read "n" strict after = some (num 1,after) ∧
    read "m" strict after = some (num 1,after) := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A normal comparison must bypass every possible diagnostic continuation.
The last if statement supplies undefined even after a strict directive. -/
def Observed (strict : Bool) (h : World) (name : String) (expected : Nat) :=
  ∃ v, read name strict h = some (v,h) ∧
    ∀ fail, branch fail v (num expected) h = some (.normal (some .undef),h)

theorem observed_iff {strict name h v} (ok : read name strict h = some (v,h)) :
    Observed strict h name n ↔ GeneratorMeta.strict v (num n) = true := by
  constructor
  · rintro ⟨u,read,passed⟩
    have eq := (Prod.mk.inj (Option.some.inj (read.symm.trans ok))).1
    subst u
    specialize passed (fun _ => none)
    unfold branch at passed
    cases test : GeneratorMeta.strict v (num n) with
    | false => rw [test] at passed; cases passed
    | true => rfl
  · intro same
    exact ⟨v,ok,fun fail => (ReferenceVoid.skipped same fail h).1⟩

def Runs (strict : Bool) : Program → Prop
  | .counter s a b =>
    let f := closure strict s
    prepare strict s = some (f,snapshot strict s 0) ∧
    Invoked s f false (snapshot strict s 0) (self strict s false) (num 0) (snapshot strict s 1) ∧
    Observed strict (snapshot strict s 1) s.counter a ∧
    Invoked s f true (snapshot strict s 1) (self strict s true) (num 1) (snapshot strict s 2) ∧
    Observed strict (snapshot strict s 2) s.counter b
  | .parameters n =>
    initLocals strict = some after ∧
    applyLocals strict after =
      some ((if strict then .undef else .object 0),finalFrame strict,after) ∧
    Observed strict after "m" n

def check : Program → Bool
  | .counter _ a b => GeneratorMeta.strict (num 1) (num a) && GeneratorMeta.strict (num 2) (num b)
  | .parameters n => GeneratorMeta.strict (num 1) (num n)

theorem check_iff (strict : Bool) : check p = true ↔ Runs strict p := by
  cases p with
  | counter s a b =>
    rw [check,Bool.and_eq_true]
    constructor
    · rintro ⟨x,y⟩
      exact ⟨initialized strict s,(calls strict s).1,(observed_iff (observed strict s 1)).mpr x,
        (calls strict s).2,(observed_iff (observed strict s 2)).mpr y⟩
    · rintro ⟨_,_,x,_,y⟩
      exact ⟨(observed_iff (observed strict s 1)).mp x,(observed_iff (observed strict s 2)).mp y⟩
  | parameters n =>
    obtain ⟨init,inv,_,_,_,last⟩ := local_effect strict
    exact ⟨fun ok => ⟨init,inv,(observed_iff last).mpr ok⟩,fun h => (observed_iff last).mp h.2.2⟩

end JsProof.Test262.ReferenceCounter
