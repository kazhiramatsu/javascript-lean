import Test262SmStrictLengthData

/-!
ES2025 §23.1.3.23. A branded array supplies an inherited zero length, but both writes are ordinary Set operations on the unbranded child. The two-step budget follows from the one-element push plan.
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


def base : ArraySearch.Ops Unit :=
  ArraySearch.ordinary calls (fun _ _ => none) (fun h v => match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none)

def edit : ArrayEdit.Ops Unit where
  base := base
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put h i k v := (Objects.set calls h i k v (.object i) h.nodes.length).map
    (Compound.setResult true)
  erase := fun _ _ _ => none

def request (i : Nat) (x : V) : ArrayUpdate.Request := ⟨.ends .push,.object i,[x]⟩

def schedule (i : Nat) (x : V) : List ArrayEdit.Action := [.put i 0 x,.resize i 1]

theorem prepared {h i} (size : Reads h i lengthKey (num 0)) (x : V) :
    ArrayUpdate.prepare edit h (request i x) =
      some (.normal (.ends (ArrayEnds.insert i 0 0 [x])),h) := by
  apply ArrayUpdate.ends_setup.mpr
  have measured : ArrayEdit.measure edit h i = some (.normal (.natural 0),h) :=
    (ArrayEdit.measured (ops:=edit) (get_iff.mp size)).trans rfl
  rw [ArrayEnds.captured (i:=i) (t:=h) rfl measured]
  rfl

def push (h : Store) (i : Nat) (x : V) : Option Store := do
  read h i (key "push") (.object pushId)
  let (.normal result,t) ← ArrayUpdate.invoke edit h (request i x) 2 | none
  guard (decide (result = num 1))
  own t i (indexKey 0) (some (.fresh x))
  pure t

structure Pushed (h : Store) (i : Nat) (x : V) (t : Store) : Prop where
  member : Reads h i (key "push") (.object pushId)
  executes : ArrayUpdate.Executes edit h (request i x) (.normal (num 1),t) 2
  steps : ArrayEdit.Steps edit h (schedule i x) ⟨.normal (),t,schedule i x⟩
  element : Own t i (indexKey 0) (some (.fresh x))

theorem pushed {h i x t} (size : Reads h i lengthKey (num 0))
    (ok : push h i x = some t) : Pushed h i x t := by
  obtain ⟨⟨⟩,member,ok⟩ := unpack ok
  obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
  cases c with
  | normal v =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    obtain ⟨⟨⟩,own,ok⟩ := unpack ok
    cases ok
    rw [of_decide_eq_true (guarded eq)] at ran
    obtain ⟨n,hit,_⟩ := ArrayUpdate.invoke_iff.mp ran
    obtain ⟨plan,a,ready,_,steps,len⟩ := ArrayUpdate.success hit
    cases Option.some.inj (ready.symm.trans (prepared size x))
    cases len
    exact ⟨seen member,hit,steps,descriptor own⟩
  | _ => cases ok

theorem accepted {h i k x t} (ok : edit.put h i k x = some (.normal (),t)) :
    Set calls h i k x (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨⟨status,u⟩,raw,answer⟩ := Assign.map_some ok
  cases status with
  | normal w =>
    cases w with
    | false => cases answer
    | true => cases answer;exact set_iff.mpr raw
  | _ => cases answer

theorem Pushed.order {h i x t} (ok : Pushed h i x t) :
    ∃ u, Set calls h i (indexKey 0) x (.object i) h.nodes.length (.normal true,u) ∧
      Set calls u i lengthKey (num 1) (.object i) u.nodes.length (.normal true,t) := by
  have run := ok.steps.result
  rw [schedule,ArrayEdit.perform] at run
  obtain ⟨⟨status,u⟩,placed,ok⟩ := unpack run
  cases status with
  | normal a =>
    cases a
    obtain ⟨tr,more,eq⟩ := Assign.map_some ok
    rw [ArrayEdit.perform] at more
    obtain ⟨⟨r,w⟩,setLength,rest⟩ := unpack more
    cases r with
    | normal b =>
      cases b
      cases rest
      cases eq
      exact ⟨_,accepted placed,accepted setLength⟩
    | _ => cases rest;cases eq
  | _ => cases ok

end JsProof.Test262.SmStrictLength
