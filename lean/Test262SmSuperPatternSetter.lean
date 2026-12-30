import Test262SmSuperPatternPush

/-!
The setter gets the actual derived receiver. Assert the specific value from the source before push. The unsupported branches of calls are unreachable in Setter.called and do not witness success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

open SmSuperDelete (install installed Installed)

-- The class target is resolved before the iterator advances.
def pending (field : String) : SuperRef.Pending := ⟨.object 10,str field,.object 21⟩
def expected (p : Program) (f : Nat) : Option V :=
  match f with
  | 12 => some (num p.expectedN)
  | 13 => some (.primitive (.text p.expectedS))
  | _ => none
def checkAndPush (h : Store) (slot : Nat) (x y : V) : Outcome Unit V :=
  if HarnessSelf.equal x y then
    match push h slot x with
    | some t => (.normal .undef,t)
    | none => (.typeError,h)
  else (.typeError,h)
def calls (p : Program) (slot : Nat) : Calls Unit := fun f recv args h =>
  match recv,args,expected p f with
  | .object 21,[x],some y =>
    checkAndPush h slot x y
  | _,_,_ => (.typeError,h)
def ops (p : Program) (slot : Nat) := {hooks with calls:=calls p slot}

structure Setter (p : Program) (slot i f : Nat) (field : String) (x : V)
    (o : Object) (h t : Store) : Prop where
  actual : expected p f = some x
  pushed : Pushed h slot i x o t
  called : calls p slot f (.object 21) [x] h = (.normal .undef,t)
  dispatch : Set (calls p slot) h 10 (key field) x (.object 21) h.nodes.length (.normal true,t)
  stored : SuperRef.Put (ops p slot) true h (pending field) x (.normal (),t)

theorem setter {p : Program} {slot i f : Nat} {field : String} {x : V} {o : Object} {h t : Store}
    (node : h.node 10 = some proto2)
    (fieldHit : proto2.own (key field) = some (.accessor none (some f) false false))
    (value : expected p f = some x)
    (pushed : Pushed h slot i x o t) : Setter p slot i f field x o h t := by
  have body : calls p slot f (.object 21) [x] h = (.normal .undef,t) := by
    unfold calls
    rw [value]
    change checkAndPush h slot x x = _
    rw [checkAndPush,(HarnessSelf.same_iff x x).mpr rfl,pushed.run]
    rfl
  have path : Set (calls p slot) h 10 (key field) x (.object 21) h.nodes.length (.normal true,t) := by
    refine ⟨_,Search.mono (.own (n:=0) node fieldHit)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)),?_⟩
    change Write (calls p slot) h (key field) x (.object 21)
      (some (.accessor none (some f) false false)) _
    have use := Write.setter (call:=calls p slot) (h:=h) (k:=key field) (v:=x)
      (this:=.object 21) (g:=none) (s:=f) (e:=false) (c:=false)
    rw [body] at use
    exact use
  exact ⟨value,pushed,body,path,.normal (x:=10) (t:=h) rfl
    (.normal (x:=key field) (t:=h) rfl ⟨_,path,rfl⟩)⟩

def Matched (p : Program) := num p.expectedN = v p ∧ Objects.Value.primitive (.text p.expectedS) = w p
def checks (p : Program) :=
  HarnessSelf.equal (v p) (num p.expectedN) &&
    HarnessSelf.equal (w p) (.primitive (.text p.expectedS))

theorem checks_iff {p} : checks p = true ↔ Matched p := by
  constructor
  · intro h
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨((HarnessSelf.same_iff ..).mp i).symm,((HarnessSelf.same_iff ..).mp j).symm⟩
  · rintro ⟨i,j⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨(HarnessSelf.same_iff ..).mpr i.symm,(HarnessSelf.same_iff ..).mpr j.symm⟩

end JsProof.Test262.SmSuperPattern
