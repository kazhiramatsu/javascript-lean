import Test262SmStrictSlotsBody
import ObjectArgumentsSelection
import ObjectDefineProperties
import Test262FunctionNewRealm

/-!
Zero-formal arguments use the visible ordinary slots in both modes. DefineProperties performs the shared collection and ordered commit passes. The returned ECMAScript function is constructed together with its ordinary prototype and reflected length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSlots
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open SmStrictWrites (Store calls hooks props deletion pureExpr)

def args := [num 0,num 1,num 2,num 3]

theorem no_binding (mode : Bool) (i : Nat) :
    Arguments.Selection.linked mode args.length [] i = false := by
  unfold Arguments.Selection.linked
  split
  · rfl
  · rw [List.drop_nil]

def argumentObject := Arguments.visible 0 args

theorem argument_slot {i : Nat} (small : i < 4) :
    argumentObject.own (indexKey i) = (Arguments.atIndex args i).map Descriptor.fresh :=
  Arguments.initial_index _ _ _ (by decide)
    (Nat.lt_trans small (by decide : 4 < Arrays.maxLength))

def source (f : Flags) : Store :=
  let t : SmStrictWrites.Table := ⟨0,1,2,3,f.writable1,f.configurable2,f.writable3,f.configurable3⟩
  (SmStrictWrites.world t false).setNode SmStrictWrites.receiver argumentObject

def define (f : Flags) :=
  Objects.Properties.defineProperties hooks (source f) 3 SmStrictWrites.receiver SmStrictWrites.bag

def configured (f : Flags) : Option Store := do
  let (.normal x,t) ← define f | none
  guard (decide (x = .object SmStrictWrites.receiver))
  pure t

structure Configuration (f : Flags) (t : Store) : Prop where
  before : (source f).node SmStrictWrites.receiver = some argumentObject
  applied : Objects.Properties.DefinesMany hooks (source f) 3 SmStrictWrites.receiver
    SmStrictWrites.bag (.normal (.object SmStrictWrites.receiver),t)
  isolated : ∀ mode i, Arguments.Selection.linked mode args.length [] i = false

theorem configured_iff {f t} : configured f = some t ↔ Configuration f t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,call,ok⟩ := unpack ok
    cases c with
    | normal x =>
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have eq : x = .object SmStrictWrites.receiver := of_decide_eq_true (guarded same)
      cases eq
      exact ⟨rfl,Objects.Properties.defineProperties_iff.mp call,no_binding⟩
    | _ => cases ok
  · intro ok
    unfold configured define
    rw [ok.applied.run];rfl

def fn (arity : Nat) := FunctionNew.ordinary FunctionNew.start "" arity

structure Fresh (n i : Nat) (h : Store) : Prop where
  function : FunctionNew.start.node i = none
  proto : FunctionNew.start.node FunctionNew.start.nodes.length = none
  result : h.node FunctionNew.start.nodes.length = some (FunctionNew.ordinaryPrototype i)
  fields : ∃ o, h.node i = some o ∧
    o.own (key "prototype") = some (.data (.object FunctionNew.start.nodes.length) true false false) ∧
    o.own lengthKey = some (.data (num n) false false true)

theorem fresh (n : Nat) : Fresh n (fn n).1 (fn n).2 := by
  obtain ⟨_,first,second,p,f,_⟩ := FunctionNew.pair FunctionNew.start "" n
  obtain ⟨_,link,size,_⟩ := FunctionNew.metadata (fn n).1 "" n FunctionNew.start.nodes.length
  exact ⟨second,first,p,_,f,link,size⟩

def create : Subject → Option (Nat × Store)
  | .function n => some (fn n)
  | .args f => do pure (SmStrictWrites.receiver,← configured f)

inductive Created : Subject → Nat → Store → Prop
  | function : Fresh n i h → Created (.function n) i h
  | arguments : Configuration f t → Created (.args f) SmStrictWrites.receiver t

theorem created {s i h} (ok : create s = some (i,h)) : Created s i h := by
  cases s with
  | function n =>
    have eq : fn n = (i,h) := Option.some.inj ok
    have proof := fresh n
    rw [eq] at proof
    exact .function proof
  | args f =>
    obtain ⟨_,hit,ok⟩ := unpack ok
    cases ok
    exact .arguments (configured_iff.mp hit)

end JsProof.Test262.SmStrictSlots
