import Test262SmStrictLengthConstruct

/-!
The same child image applies to Object.create followed by an explicit length assignment. Parent preservation includes prior constructor or slowify data where present. Fresh allocations are threaded between all four trials.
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


def descriptorOps : Properties.Hooks Unit := ⟨calls,fun _ _ => false⟩

def direct (m : Bool) (h : Store) (p : Nat) (s : SetLength) : Option Store := do
  let (.normal (.object i),u) ← Creation.run descriptorOps h (some p) none | none
  emptyChild u i p
  let t ← assign m u i "length" (num s.written)
  report u t i p (num s.expected)
  pure t

def Direct (m : Bool) (h : Store) (p : Nat) (s : SetLength) (t : Store) :=
  ∃ i u, Creation.Creates descriptorOps h (some p) none (.normal (.object i),u) ∧
    Child u i p ∧ Writes m u i "length" (num s.written) t ∧ Image u t i p (num s.expected)

theorem written {m h p s t} (ok : direct m h p s = some t) : Direct m h p s t := by
  obtain ⟨⟨c,u⟩,made,ok⟩ := unpack ok
  cases c with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨⟨⟩,fresh,ok⟩ := unpack ok
      obtain ⟨z,w,ok⟩ := unpack ok
      obtain ⟨⟨⟩,check,ok⟩ := unpack ok
      cases ok
      exact ⟨_,_,Creation.run_iff.mp made,child fresh,assigned w,reported check⟩
    | _ => cases ok
  | _ => cases ok

def perform (m : Bool) (s : Program) : Option Store := do
  let h ← run m initial true s.element s.own
  let u ← run m h false s.element s.inherited
  let (a,v) ← factory.create u .empty
  let w ← assign m v a "slowify" (num s.slowify)
  own w a (key "slowify") (some (.fresh (num s.slowify)))
  let t ← direct m w a s.throughInstance
  read t ctorId (key "prototype") (.object arrayId)
  direct m t arrayId s.throughPrototype

def Executed (m : Bool) (s : Program) (out : Store) :=
  ∃ h u a v w t,
    Tested m initial true s.element s.own h ∧ Tested m h false s.element s.inherited u ∧
    Arrays.Creates factory u .empty a v ∧ Writes m v a "slowify" (num s.slowify) w ∧
    Own w a (key "slowify") (some (.fresh (num s.slowify))) ∧
    Direct m w a s.throughInstance t ∧ Reads t ctorId (key "prototype") (.object arrayId) ∧
    Direct m t arrayId s.throughPrototype out

theorem executed {m s out} (ok : perform m s = some out) : Executed m s out := by
  obtain ⟨h,a,ok⟩ := unpack ok
  obtain ⟨u,b,ok⟩ := unpack ok
  obtain ⟨⟨i,v⟩,made,ok⟩ := unpack ok
  obtain ⟨w,extra,ok⟩ := unpack ok
  obtain ⟨⟨⟩,has,ok⟩ := unpack ok
  obtain ⟨t,one,ok⟩ := unpack ok
  obtain ⟨⟨⟩,lookup,two⟩ := unpack ok
  exact ⟨_,_,_,_,_,_,tested a,tested b,Arrays.create_iff.mp made,assigned extra,descriptor has,
    written one,seen lookup,written two⟩

def approved m p := (perform m p).isSome

def Runs m p := ∃ t, perform m p = some t ∧ Executed m p t

theorem approved_iff {m p} : approved m p = true ↔ Runs m p := by
  unfold approved
  constructor
  · intro ok
    cases hit : perform m p with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨t,hit,executed hit⟩
  · rintro ⟨_,hit,_⟩
    rw [hit];rfl

end JsProof.Test262.SmStrictLength
