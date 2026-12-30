import Test262TemporalMonthPriorityStop

/-!
Thread the realm and heap through a single assertion. Conversions that can stop before normal ISO resolution have dedicated rules. A symbolic year advances the symbol supply once, including when its field is never read.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

structure InputBag where
  fields : Bag
  symbol : Bool
  expected : Fault
  deriving Lean.ToExpr

def InputBag.trial (x : InputBag) : Trial := ⟨x.fields,false,x.expected⟩

def eligible (f : Family) (x : InputBag) :=
  shape f x.fields &&
  (if x.symbol then priority f x.fields x.expected
   else negative f x.fields x.expected || TemporalISOResolution.accepts f x.trial)

def putSymbol (r : Realm) (w : World S) (xs : Bag) : World S :=
  let next := {w with symbol := w.symbol+1}
  next.push (build r w.symbol xs) none

structure Special (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family)
    (x : InputBag) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  callable : r.calls r.fn = true
  kind : x.symbol = true
  shapeOK : shape f x.fields = true
  fresh : w.heap.node w.heap.nodes.length = none
  field : Held r w.symbol w.heap.nodes.length x.fields (putSymbol r w x.fields)
  stopped : Stop (putSymbol r w x.fields) w.heap.nodes.length w.symbol f x.fields x.expected
  caught : TemporalTypes.Caught r e (putSymbol r w x.fields) t x.expected
  advanced : t.symbol = w.symbol+1

structure Below (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family)
    (x : InputBag) (w u t : World S) (i : ObjectId) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  callable : r.calls r.fn = true
  kind : x.symbol = false
  shapeOK : shape f x.fields = true
  input : TemporalTypes.Made r w x.fields i u
  node : Stored r x.fields i u
  stopped : Negative u i f x.fields x.expected
  caught : TemporalTypes.Caught r e u t x.expected

inductive Run (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family)
    (x : InputBag) (w t : World S) : Prop where
  | symbol : Special strict r e f x w t → Run strict r e fn f x w t
  | month {u : World S} {i : ObjectId} : Below strict r e f x w u t i → Run strict r e fn f x w t
  | ordinary : x.symbol = false → TemporalISOResolution.Invoke strict r e fn f x.trial w t →
      Run strict r e fn f x w t

theorem kept {err : Fault} (h : TemporalTypes.Caught r e w t err) : t.symbol = w.symbol := by
  obtain ⟨i,eq,_⟩ := h
  have right := congrArg Prod.snd eq
  have same := congrArg World.symbol right.symm
  exact same

theorem run (strict : Bool) (c : Context r e fn f w) {x : InputBag}
    (ok : eligible f x = true) : ∃ t, Run strict r e fn f x w t ∧ w.extendsHeap t := by
  rw [eligible,Bool.and_eq_true] at ok
  have acceptable := ok.1
  rw [shape,Bool.and_eq_true,Bool.and_eq_true] at acceptable
  have h := acceptable.1.1
  have good := ok.2
  cases eq : x.symbol with
  | true =>
    rw [ite_eq_left eq] at good
    let z := {w with symbol := w.symbol+1}
    obtain ⟨fresh,node,slot,ext⟩ := World.push_state z (build r w.symbol x.fields) none
    have stored : Held r w.symbol w.heap.nodes.length x.fields (putSymbol r w x.fields) :=
      ⟨node,slot⟩
    have later : w.extendsHeap (putSymbol r w x.fields) := ext
    have cc := c.more later
    have stop := stopped cc.parent h stored good
    obtain ⟨t,caught,more⟩ := TemporalTypes.caught cc.realm x.expected
    exact ⟨_,.symbol ⟨c.realm.site.resolved strict,c.realm.site.callable,eq,ok.1,fresh,
      stored,stop,caught,kept caught⟩,World.append later more⟩
  | false =>
    rw [eq,ite_eq_right (by decide : ¬ false = true),Bool.or_eq_true] at good
    rcases good with bad|ordinary
    · obtain ⟨i,u,fresh,stored,wu⟩ := TemporalTypes.made r w x.fields
      have cc := c.more wu
      have stop := nonpositive cc.parent h stored bad
      obtain ⟨t,caught,more⟩ := TemporalTypes.caught cc.realm x.expected
      exact ⟨_,.month ⟨c.realm.site.resolved strict,c.realm.site.callable,eq,ok.1,
        fresh,stored,stop,caught⟩,World.append wu more⟩
    · obtain ⟨t,done,more⟩ := TemporalISOResolution.invoke strict c ordinary
      exact ⟨_,.ordinary eq done,more⟩

end JsProof.Test262.TemporalMonthPriority
