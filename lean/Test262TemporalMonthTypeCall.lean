import Test262TemporalMonthTypeConvert
import Test262TemporalFieldValue

/-!
The diagnostic message is evaluated before entering the arrow passed to assert.throws. Preserve the original month code value in the literal. Get the preceding fields in code unit order and stop at the first non-string result of ParseMonthCode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {x y : V}
variable {q : Sample} {qs : List Sample} {vs : List V}

structure Form where
  family : Family
  fields : Bag
  expected : Fault
  deriving Lean.ToExpr

def checkForm (b : Form) :=
  supported b.family && TemporalTypes.represents b.fields false b.family &&
    TemporalISOResolution.present b.fields .monthCode &&
    scan b.fields (leading b.family) && decide (b.expected = .type)

theorem before {f : Family} (h : supported f = true) : .monthCode ∉ leading f := by
  cases f <;> first | decide | cases h

structure Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (b : Form)
    (q : Sample) (x : V) (w u t : World S) (i : ObjectId) : Prop where
  actual : Backed r fn w q x
  message : Message r fn w q x
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site b.family).target
  callable : r.calls r.fn = true
  fresh : w.heap.node i = none
  position : i = w.heap.nodes.length
  made : u = w.push (TemporalFieldValue.build r .monthCode x b.fields) none
  stored : TemporalFieldValue.Held r .monthCode x i b.fields u
  valid : TemporalTypes.represents b.fields false b.family = true
  order : ∃ rest, keys b.family = leading b.family ++ .monthCode :: rest
  earlier : Access u i b.fields (leading b.family)
  last : TemporalFieldValue.ReadAt u i .monthCode x
  convert : Converted r fn u q x
  nonString : primitive (output q x) = true
  expected : b.expected = .type
  caught : TemporalTypes.Caught r e u t b.expected

def Invoke (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (b : Form)
    (q : Sample) (x : V) (w t : World S) := ∃ u i, Call strict r e fn b q x w u t i

theorem invoke (strict : Bool) {b : Form} (env : Environment r e fn b.family w)
    (ok : checkForm b = true) (h : Backed r fn w q x) :
    ∃ t, Invoke strict r e fn b q x w t ∧ w.extendsHeap t := by
  rw [checkForm,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have supported := ok.1.1.1.1
  let u := w.push (TemporalFieldValue.build r .monthCode x b.fields) none
  obtain ⟨fresh,node,slot,wu⟩ := World.push_state w (TemporalFieldValue.build r .monthCode x b.fields) none
  have stored : TemporalFieldValue.Held r .monthCode x w.heap.nodes.length b.fields u :=
    ⟨node,slot⟩
  have entered := env.more wu
  have steps := stored.access entered.ctx.parent (before supported) ok.1.2
  obtain ⟨cv,wrong⟩ := converted entered (h.more wu)
  obtain ⟨t,caught,ut⟩ := TemporalTypes.caught entered.ctx.realm b.expected
  exact ⟨t,⟨u,_,h,message env h,env.ctx.realm.site.resolved strict,env.ctx.realm.site.callable,
    fresh,rfl,rfl,stored,ok.1.1.1.2,TemporalISOResolution.cut supported,steps,
    stored.last ok.1.1.2,cv,wrong,of_decide_eq_true ok.2,caught⟩,World.append wu ut⟩

end JsProof.Test262.TemporalMonthType
