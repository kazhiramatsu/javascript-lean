import Test262SmStrictReceiverRead

/-!
Projection of one fresh realm. Function identities, globals and prototype cells are disjoint. Entry guards will exclude calls and references before initialization. Only constructor prototypes and keys used by these Scripts are observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictReceiver
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


abbrev Store := Heap Unit
def global := 6
def objectId := 7

def Kind.proto : Kind → Nat
  | .object => 0 | .boolean => 2 | .number => 3 | .string => 4 | .symbol => 5

def Kind.ctor : Kind → Nat
  | .object => 8 | .boolean => 9 | .number => 10 | .string => 11 | .symbol => 12

def Target.id : Target → Nat
  | .strict => 13 | .lenient => 14 | .negative => 15 | .recurse => 16 | .strictRecurse => 17

def proto : V → Option Nat
  | .primitive (.flag _) => some Kind.boolean.proto
  | .primitive (.number _) => some Kind.number.proto
  | .primitive (.text _) => some Kind.string.proto
  | .symbol _ => some Kind.symbol.proto
  | _ => none

def box := Assign.freshBox proto (fun (_ : Unit) _ _ => ())
def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def ordinaryObj : Object := {prototype:=some 0}
def prototypeKey := ConstructorRealm.protoKey

def constructor (i : Nat) (writable : Bool) : Object :=
  {prototype:=some 1,properties:=[(prototypeKey,.data (.object i) writable false false)]}

def builtin (k : Kind) := constructor k.proto false

def functionPrototype : Object :=
  {prototype:=some 0,properties:=[
    (key "call",.data (.object 23) true false true),
    (key "bind",.data (.object 24) true false true)]}

def initial : Store :=
  ⟨[{},functionPrototype,ordinaryObj,ordinaryObj,ordinaryObj,ordinaryObj,ordinaryObj,ordinaryObj,
    builtin .object,builtin .boolean,builtin .number,builtin .string,builtin .symbol,
    constructor 18 true,constructor 19 true,constructor 20 true,constructor 21 true,constructor 22 true,
    ordinaryObj,ordinaryObj,ordinaryObj,ordinaryObj,ordinaryObj,
    {prototype:=some 1},{prototype:=some 1}],()⟩

def parent : HasInstance.Read Unit := fun h i => do
  pure (.normal (← h.node i).prototype,h)

def prototype (h : Store) (id : Nat) := get calls h id prototypeKey (.object id) 1

def types : HasInstance.Ops Unit :=
  ⟨fun _ i => 8 ≤ i && i ≤ 12,fun _ _ => none,fun _ _ _ => none,prototype,
    fun h i p => HasInstance.follow parent p 4 h i⟩

def constructors : ConstructorRealm.Ops Unit :=
  ⟨calls,fun _ => some ⟨0,1⟩,1⟩

def instanceTest (h : Store) (x : V) : Option Kind → Option V
  | none => some x
  | some k => do
    let (.normal b,_) ← HasInstance.run types h (.object k.ctor) x | none
    pure (flag b)

inductive Observed (h : Store) (x : V) : Option Kind → V → Prop
  | direct : Observed h x none x
  | member : HasInstance.ResultOf types h (.object k.ctor) x (.normal b,t) →
      Observed h x (some k) (flag b)

theorem observed {h x k v} (ok : instanceTest h x k = some v) : Observed h x k v := by
  cases k with
  | none => cases ok;exact .direct
  | some k =>
    obtain ⟨⟨r,t⟩,hit,ok⟩ := unpack ok
    cases r with
    | normal b => cases ok;exact .member (HasInstance.run_iff.mp hit)
    | _ => cases ok

theorem fixed {h x desc v t} (step : Objects.Read calls h x desc (.normal v,t)) : t = h := by
  cases step <;> rfl

theorem Observed.chain {h i k y} (ok : Observed h (.object i) (some k) y) :
    ∃ p b t, Get calls h k.ctor prototypeKey (.object k.ctor) 1 (.normal (.object p),h) ∧
      HasInstance.Visited parent p h i (.normal b,t) ∧ y = flag b := by
  cases ok with
  | member membership =>
    have r : HasInstance.route types h (.object k.ctor) (.object i) = .inspect k.ctor i := by
      cases k <;> rfl
    rw [HasInstance.ResultOf,r] at membership
    obtain ⟨_,first,more⟩ := membership
    cases more with
    | walked walk =>
      have read := get_iff.mpr first
      obtain ⟨_,search,got⟩ := read
      cases fixed got
      exact ⟨_,_,_,⟨_,search,got⟩,HasInstance.visited walk,rfl⟩

end JsProof.Test262.SmStrictReceiver
