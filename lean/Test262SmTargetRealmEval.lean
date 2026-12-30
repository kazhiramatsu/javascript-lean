import Test262SmTargetRealmRead
import Test262EvalOtherRealmContext
import Test262EvalResultTransfer

/-!
A host-created realm, an indirect call to its intrinsic eval, and an ordinary function with its own prototype in that realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetRealm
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype)

open EvalOtherRealm (Realm)

-- Object references carry their origin realm. Admission to the foreign
-- realm does not confuse local objects with equal table positions.
structure Ref where
  realm : Realm
  id : Nat
  deriving DecidableEq

def unbox : Ref → Option Nat
  | ⟨.other,i⟩ => some i
  | _ => none

theorem unbox_iff {r i} : unbox r = some i ↔ r = ⟨.other,i⟩ := by
  obtain ⟨kind,id⟩ := r
  cases kind with
  | home => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | other =>
    constructor
    · intro ok;cases ok;rfl
    · intro ok;cases ok;rfl

theorem distinct (i : Nat) : (Ref.mk .other i) ≠ ⟨.home,i⟩ :=
  fun h => nomatch h

def realm : Store :=
  ⟨FunctionNew.start.nodes ++ [GeneratorMeta.fn 1 "eval" 1,
    {prototype:=some 0,properties:=[GeneratorMeta.hidden "eval" (.object 4) true]}],()⟩

def imported : Ref := ⟨.other,7⟩

def created := (ordinary realm "" 1).2

structure Active (h : Store) : Prop where
  root : h.node 0 = some FunctionNew.root
  parent : h.node 6 = some (ordinaryPrototype 7)
  callee : h.node 7 = some (ordinaryFunction "" 1 6)

theorem active : Active created := ⟨rfl,rfl,rfl⟩

theorem Active.read {h} (ok : Active h) :
    Get deny h 7 (key "prototype") (.object 7) 1 (.normal (.object 6),h) :=
  ⟨_,.own ok.callee rfl,.data⟩

def engine : EvalResult.Engine String Store where
  parse code := (decode code).map (fun k => .body false k)
  eval direct strict _ h := do
    guard (!direct && !strict)
    let (id,t) := ordinary h "" 1
    pure (.normal (.object id),t)

structure ForeignCall (caller : Bool) (code : Text) (k : String) : Prop where
  global : unbox ⟨.other,5⟩ = some 5
  read : Get deny realm 5 (key "eval") (.object 5) 1 (.normal (.object 4),realm)
  callee : (Ref.mk .other 4) ≠ ⟨.home,4⟩
  indirect : (EvalResult.Site.mk caller false).strict false = false
  parsed : Parsed code k
  evaluated : EvalResult.Performs engine true ⟨caller,false⟩ (.primitive (.text code)) realm
    (.normal (.object 7)) created
  fresh : realm.node 7 = none
  callable : Active created

theorem foreign_iff {caller code k} : decode code = some k ↔ ForeignCall caller code k := by
  constructor
  · intro ok
    have parsed : engine.parse code = some (.body false k) := by
      change (decode code).map _ = _
      rw [ok];rfl
    exact ⟨rfl,get_iff.mpr rfl,distinct _,rfl,decode_iff.mp ok,
      EvalResult.Performs.complete (c:=.normal (.object 7)) (text:=code) rfl rfl parsed rfl,rfl,active⟩
  · exact fun ok => decode_iff.mpr ok.parsed

theorem disabled (caller : Bool) (code : Text) :
    EvalResult.perform engine false ⟨caller,false⟩ (.primitive (.text code)) realm = none := rfl

end JsProof.Test262.SmTargetRealm
