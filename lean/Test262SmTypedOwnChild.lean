import Test262SmTypedOwnParent

/-!
Concrete constructor prototypes expose two own names. The 2026 Uint8Array intrinsic alone exposes four additional methods. Sorting the fresh result is independent of the intrinsic creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open Enumerate (stringsOf ordinary Enumerates Created names_created)
open GeneratorMeta (hidden)
open ArraySort (Ordered sorted_iff)

def nativeByte : Ctor := ⟨.uint8,false⟩
def special (c : Ctor) : Bool := HarnessSelf.equal c.value nativeByte.value

theorem special_iff (c : Ctor) : special c = true ↔ c = nativeByte := by
  cases c with
  | mk e sh => cases e <;> cases sh <;> decide

theorem same_name : (Ctor.mk .uint8 true).binding = nativeByte.binding ∧
    special ⟨.uint8,true⟩ = false ∧ special nativeByte = true := ⟨rfl,rfl,rfl⟩

def extraMethods := MethodExtensions.edition26.filter fun m =>
  decide (m.owner = ["Uint8Array","prototype"])

def extend : Nat → List Properties.Method → List (Key × Descriptor)
  | _,[] => []
  | i,m::ms => hidden m.key (.object i) true :: extend (i+1) ms

def byteKeys := ["setFromBase64","setFromHex","toBase64","toHex"]

theorem alphabet :
    extraMethods.map Properties.Method.key = byteKeys ∧
    extraMethods.map Properties.Method.length = [1,1,0,0] := ⟨rfl,rfl⟩

-- Local projection from the shell. Reserve four fresh function slots for
-- the 2026 Uint8Array prototype. The shared class extends %TypedArray%.
def child (c : Ctor) : Objects.Object :=
  let o := SmTypedShell.ctorPrototype c
  {o with properties := o.properties ++ (if special c then extend 15 extraMethods else [])}

def keys (b : Bool) :=
  [str "BYTES_PER_ELEMENT",str "constructor"] ++ if b then byteKeys.map str else []

theorem visible (c : Ctor) :
    (child c).prototype = some 3 ∧
    (child c).own (key "constructor") = some (.data (.object 10) true false true) ∧
    (child c).own (key "BYTES_PER_ELEMENT") =
      some (.data (num c.element.bytes) false false false) ∧
    stringsOf true (child c) = [str "constructor",str "BYTES_PER_ELEMENT"] ++
      (if special c then byteKeys.map str else []) := by
  unfold child
  cases special c <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem noInherited (c : Ctor) (q : Query) :
    (child c).own (.string q.units) = none := by
  unfold child
  cases special c <;> cases q <;> rfl

theorem sortedKeys (c : Ctor) :
    Ordered byText (stringsOf true (child c)) (keys (special c)) := by
  rw [(visible c).2.2.2]
  apply sorted_iff.mp
  cases special c <;> rfl

def CheckedChild (c : Ctor) (o : Objects.Object) :=
  ∀ h : Store, ∀ id, h.node id = some o →
    ∀ f : Arrays.Factory Unit, ∀ call box,
      ∃ out j z, Enumerates (ordinary f call box) h .names (.object id) out ∧
        out.result = .normal j ∧ Created f h (stringsOf true o) j out.heap ∧
        Reordered call out.heap j (stringsOf true o) (keys (special c)) z

theorem orderedChild {c : Ctor} {o : Objects.Object}
    (perm : (stringsOf true o).Perm (stringsOf true (child c))) : CheckedChild c o := by
  intro h id node f call box
  have sorted := independent (sortedKeys c) perm
  have small : (stringsOf true o).length ≤ Arrays.maxLength := by
    rw [← sorted.length]
    cases special c <;> decide
  obtain ⟨out,j,steps,done,made⟩ := names_created node small f call box
  obtain ⟨z,write⟩ := sort_names call made sorted
  exact ⟨out,j,z,steps,done,made,write⟩

def amount (b : Bool) := if b then 6 else 2

theorem cells {call : Calls Unit} {h i xs t b}
    (result : Reordered call h i xs (keys b) t) :
    ∃ o, t.node i = some o ∧
      o.own (indexKey 0) = some (.fresh (str "BYTES_PER_ELEMENT")) ∧
      o.own (indexKey 1) = some (.fresh (str "constructor")) ∧
      o.own lengthKey = some (Arrays.lengthDesc (amount b) true) := by
  obtain ⟨_,o,hit,len,_⟩ := result.shape
  have a := result.values 0 (str "BYTES_PER_ELEMENT") rfl
  have d := result.values 1 (str "constructor") rfl
  rw [ArraySort.Dense.field,hit] at a d
  have size : xs.length = amount b := result.ordered.length.symm.trans (by cases b <;> rfl)
  rw [size] at len
  exact ⟨o,hit,a,d,len⟩

end JsProof.Test262.SmTypedOwn
