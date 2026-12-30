import Test262SmStrictLengthPush

/-!
Both calls allocate their own constructor, array literal and ordinary child. Assigning the non-index constructor property changes inherited lookup, not the kind of object created by the base [[Construct]].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLength
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictReceiver (Store calls constructors)
open SmStrictPut (same assignment)
open Assign (lengthKey indexKey)


def body : BaseCall.Body Unit := fun _ h => some (.normal .undef,h)

def optional (m : Bool) (h : Store) (p i : Nat) (setConstructor : Bool) : Option Store :=
  if setConstructor then do
    read h i (key "prototype") (.object p)
    assign m h p "constructor" (.object i)
  else some h

def Changed (m : Bool) (h : Store) (p i : Nat) (flag : Bool) (t : Store) :=
  if flag then Reads h i (key "prototype") (.object p) ∧
    Writes m h p "constructor" (.object i) t else h = t

theorem changed {m h p i flag t} (ok : optional m h p i flag = some t) :
    Changed m h p i flag t := by
  cases flag with
  | false => exact Option.some.inj ok
  | true =>
    unfold optional at ok
    rw [ite_eq_left rfl] at ok
    obtain ⟨⟨⟩,hit,ok⟩ := unpack ok
    exact And.intro (seen hit) (assigned ok)

def construct (m : Bool) (h : Store) (setConstructor : Bool) :
    Option (Nat × Nat × Store) := do
  let (f,start) := FunctionNew.ordinary h "C" 0
  let (p,a) ← factory.create start .empty
  let b ← assign m a f "prototype" (.object p)
  let c ← optional m b p f setConstructor
  read c p (key "constructor") (.object (if setConstructor then f else ctorId))
  let (.normal i,t) ← BaseCall.run constructors body f c | none
  emptyChild t i p
  pure (i,p,t)

structure Made (m : Bool) (h : Store) (setConstructor : Bool) (i p : Nat) (t : Store) : Prop where
  allocated : ∃ f start a b c,
    FunctionNew.ordinary h "C" 0 = (f,start) ∧
    start.node f = some (FunctionNew.ordinaryFunction "C" 0 h.nodes.length) ∧
    Arrays.Creates factory start .empty p a ∧
    Writes m a f "prototype" (.object p) b ∧
    Changed m b p f setConstructor c ∧
    Reads c p (key "constructor") (.object (if setConstructor then f else ctorId)) ∧
    BaseCall.Called constructors body f c (.normal i,t)
  inherited : Child t i p

theorem constructed {m h b i p t} (ok : construct m h b = some (i,p,t)) :
    Made m h b i p t := by
  obtain ⟨⟨j,a⟩,created,ok⟩ := unpack ok
  obtain ⟨u,write,ok⟩ := unpack ok
  obtain ⟨c,extra,ok⟩ := unpack ok
  obtain ⟨⟨⟩,read,ok⟩ := unpack ok
  obtain ⟨⟨r,v⟩,ran,ok⟩ := unpack ok
  cases r with
  | normal k =>
    obtain ⟨⟨⟩,fresh,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨_,_,_,_,_,rfl,(FunctionNew.pair h "C" 0).2.2.2.2.1,Arrays.create_iff.mp created,
      assigned write,changed extra,seen read,BaseCall.run_iff.mp ran⟩,child fresh⟩
  | _ => cases ok

def run (m : Bool) (h : Store) (b : Bool) (x : Text) (n : Nat) : Option Store := do
  let (i,p,u) ← construct m h b
  let t ← push u i (.primitive (.text x))
  report u t i p (num n)
  pure t

def Tested (m : Bool) (h : Store) (b : Bool) (x : Text) (n : Nat) (t : Store) :=
  ∃ i p u, Made m h b i p u ∧ Pushed u i (.primitive (.text x)) t ∧ Image u t i p (num n)

theorem tested {m h b x n t} (ok : run m h b x n = some t) : Tested m h b x n t := by
  obtain ⟨⟨i,p,u⟩,created,ok⟩ := unpack ok
  obtain ⟨w,add,ok⟩ := unpack ok
  obtain ⟨⟨⟩,answer,ok⟩ := unpack ok
  cases ok
  have done := constructed created
  exact ⟨i,p,u,done,pushed done.inherited.2 add,reported answer⟩

end JsProof.Test262.SmStrictLength
