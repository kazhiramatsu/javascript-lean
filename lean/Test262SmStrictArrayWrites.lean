import Test262SmStrictArrayRealm
import Test262NumberText

/-!
Map a refused write or delete to the built-in throwing path independently of the strictness of the caller. Remember the exact refusal as a ghost field without rolling back earlier effects. The only operation on a splice result is on the freshly allocated Array. Number keys for the default sort use UTF-16, not numeric order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

def remember (failure : Lock) (i : Nat) (k : Key) : Outcome MaybeError Bool → Outcome MaybeError Unit
  | (.normal false,h) => (.typeError,{h with extra:=some (failure,i,k)})
  | (.normal true,h) => (.normal (),h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

theorem denied (failure : Lock) (i k) (h : Memory) :
    (remember failure i k (.normal false,h)).1 = .typeError ∧
    (remember failure i k (.normal false,h)).2.nodes = h.nodes ∧
    (remember failure i k (.normal false,h)).2.extra = some (failure,i,k) :=
  ⟨rfl,rfl,rfl⟩

def erase (h : Memory) (i : Nat) (k : Key) :=
  (Deletion.remove h i k).map (remember .fixed i k)

theorem erased {h i k out} (ok : erase h i k = some out) :
    ∃ raw, Deletion.Removed h i k raw ∧ remember .fixed i k raw = out := by
  obtain ⟨raw,done,eq⟩ := Assign.map_some ok
  exact ⟨raw,Deletion.remove_iff.mp done,eq⟩

def borrowed (h : Memory) (i : Nat) (k : Key) (v : V) :=
  (Objects.set calls h i k v (.object i) h.nodes.length).map (remember .readOnly i k)

theorem written {h i k v out} (ok : borrowed h i k v = some out) :
    ∃ raw, Set calls h i k v (.object i) h.nodes.length raw ∧ remember .readOnly i k raw = out := by
  obtain ⟨raw,done,eq⟩ := Assign.map_some ok
  exact ⟨raw,set_iff.mpr done,eq⟩

def resize (o : Object) (n : Nat) : V → Option (Bool × Object)
  | .primitive (.number x) => do pure (Arrays.resize o n (← Arrays.asLength x))
  | _ => none

def adjust (o : Object) (n : Nat) (k : Key) (v : V) : Option (Bool × Object) :=
  if k = lengthKey then resize o n v else do
    let _ ← k.arrayIndex
    pure (Arrays.writeElement o n true k v)

def exotic (h : Memory) (i : Nat) (k : Key) (v : V) : Option (Outcome MaybeError Unit) := do
  let o ← h.node i
  let (len,true) ← Arrays.lengthOf o | none
  let (ok,r) ← adjust o len k v
  pure (remember .readOnly i k (.normal ok,h.setNode i r))

theorem indexed {h i k v out j} (index : k.arrayIndex = some j)
    (done : exotic h i k v = some out) :
    ∃ o n b t, h.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      Arrays.writeElement o n true k v = (b,t) ∧
      remember .readOnly i k (.normal b,h.setNode i t) = out ∧
      (b = false → t = o) := by
  obtain ⟨o,node,ok⟩ := unpack done
  obtain ⟨⟨n,w⟩,size,ok⟩ := unpack ok
  cases w with
  | false => cases ok
  | true =>
    obtain ⟨⟨b,t⟩,change,eq⟩ := unpack ok
    have edit : Arrays.writeElement o n true k v = (b,t) := by
      rw [adjust,ite_eq_right (Arrays.index_ne_length index),index] at change
      exact Option.some.inj change
    exact ⟨o,n,b,t,node,size,edit,Option.some.inj eq,fun e => Arrays.write_refused (e ▸ edit)⟩

def put (array : Bool) (h : Memory) (i : Nat) (k : Key) (v : V) :=
  if i = source && !array then borrowed h i k v else exotic h i k v

def base : ArraySearch.Ops MaybeError :=
  ArraySearch.ordinary calls (fun _ _ => none) (fun h v => match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none)

def edit (array : Bool) : ArrayEdit.Ops MaybeError where
  base := base
  allocate := ArraySpecies.create (species array)
  create := Iteration.ArrayFrom.arrayDefine
  put := put array
  erase := erase

def range (array : Bool) : ArrayRange.Ops MaybeError :=
  ⟨edit array,fun _ _ => none,fun h => (.undef,h)⟩

def keyOf : ArraySort.Keyer
  | .primitive (.number n) => (NumberText.render n).map ArraySort.SortKey.text
  | _ => none

def sorting (array : Bool) : ArraySort.Ops MaybeError where
  range := range array
  comparison _ v := match v with
    | .primitive .undef => some (some keyOf)
    | _ => none

theorem sortNumeric {x k} (hit : keyOf (.primitive (.number x)) = some k) :
    ∃ text, k = .text text ∧ NumberText.spelling x = text ∧
      NumericText.toNumber text = some (NumberText.canonical x) := by
  obtain ⟨s,render,eq⟩ := Assign.map_some hit
  exact ⟨s,eq.symm,NumberText.render_iff.mp render⟩

end JsProof.Test262.SmStrictArray
