import Test262IfChoiceRule
import Test262ObjectBoxRealm
import Test262AsyncFromSyncSyntax
import Test262ScopeEvalInstantiation
import Test262GeneratorMetaEval

/-!
Construct only ordinary Number, Boolean and String wrappers from the admitted primitives. Fresh wrappers and named function expressions are truthy independent of their contents. The named function binding is not added to the enclosing scope. Direct eval is restricted to a complete Boolean Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open Values (Datum Number Text)
open GeneratorMeta (ascii unpack repack truth key)
abbrev V := Objects.Value

inductive Wrapper where
  | boolean | number | string
  deriving Lean.ToExpr

def Wrapper.convert : Wrapper → Datum → Option Datum
  | .boolean,x => some (.flag x.truth)
  | .number,.number n => some (.number n)
  | .number,.null => some (.number Number.posZero)
  | .string,.text s => some (.text s)
  | .string,.undef => some (.text (ascii "undefined"))
  | _,_ => none

def box (w : Wrapper) (d : Datum) (h : ObjectBox.World) : Option (V × ObjectBox.World) := do
  let x ← w.convert d
  let (.normal i,t) ← Objects.Assign.freshBox ObjectBox.realm.wrapperPrototype
    ObjectBox.remember h (.primitive x) | none
  pure (.object i,t)

theorem fresh_truth {w d h v t} (made : box w d h = some (v,t)) :
    truth v = true ∧ ∃ x i obj, w.convert d = some x ∧ v = .object i ∧ h.node i = none ∧
    t.node i = some obj ∧ t.extra = ObjectBox.remember h.extra i (.primitive x) ∧
    ∀ j o, h.node j = some o → t.node j = some o := by
  obtain ⟨x,converted,ok⟩ := unpack made
  obtain ⟨⟨r,u⟩,allocated,done⟩ := unpack ok
  obtain ⟨i,obj,_,normal,fresh,found,payload,older⟩ :=
    Objects.Assign.freshBox_effect allocated
  change r = .normal i at normal
  subst r
  cases done
  exact ⟨rfl,x,i,obj,converted,rfl,fresh,found,payload,older⟩

inductive Body where
  | give (v : Datum)
  | raise (v : Datum)
  | discard (v : Datum)
  deriving Lean.ToExpr

def Body.result : Body → Except V V
  | .give v => .ok (.primitive v)
  | .raise v => .error (.primitive v)
  | .discard _ => .ok .undef

def function (named : Bool) (h : ObjectBox.World) : V × ObjectBox.World :=
  let id := h.nodes.length
  let name := if named then "__func" else ""
  let fn := GeneratorMeta.fn ObjectBox.Brand.function.prototype name 0
    [GeneratorMeta.link (id+1) true]
  let proto : Objects.Object := {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "constructor",.data (.object id) true false true)]}
  (.object id,((h.allocate fn).2.allocate proto).2)

theorem no_global (named : Bool) (h : ObjectBox.World) :
    (function named h).2.extra.locals = h.extra.locals ∧
    truth (function named h).1 = true := ⟨rfl,rfl⟩

def inner (code : Text) : Option Bool := do
  guard (code.all (fun n => n < 128))
  guard ((ScopeEval.Inner.code code).map Char.toNat = code)
  let ts ← Runtime.Lex.scan false (code.length+1) false (ScopeEval.Inner.code code)
  let (b,[]) ← AsyncFromSync.booleanToken ts | none
  pure b

theorem inner_scanned {code b} (ok : inner code = some b) :
    code.all (fun n => n < 128) = true ∧ (ScopeEval.Inner.code code).map Char.toNat = code ∧
    ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code code) ts ∧
      AsyncFromSync.booleanToken ts = some (b,[]) := by
  obtain ⟨_,ascii,ok⟩ := unpack ok
  obtain ⟨_,roundtrip,ok⟩ := unpack ok
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨⟨v,rest⟩,token,done⟩ := unpack ok
  cases rest <;> cases done
  exact ⟨GeneratorMeta.guarded ascii,ScopeEval.allowed roundtrip,ts,Runtime.Lex.scan_sound scan,token⟩

structure Store where
  world : ObjectBox.World := ObjectBox.initial
  counter : Option Nat := none
  tested : Nat := 0
  failed : Nat := 0
  called : Nat := 0
  caught : List V := []
  evals : List (Text × Bool) := []

inductive Expr where
  | literal (v : Datum)
  | construct (w : Wrapper) (d : Datum)
  | closure (named called : Bool) (code : Body)
  | negate (expr : Expr)
  | direct (code : Text)
  | countNe (n : Nat)
  | caughtNe (v : Datum)
  deriving Lean.ToExpr

end JsProof.Test262.IfChoice
