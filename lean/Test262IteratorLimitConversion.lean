import Test262IteratorLimitRead
import ObjectArrayJoin
import Test262NumberText

/-!
Ordinary conversion of a limit precedes acquisition of next.
Array.prototype.toString obtains the original join function. Its
heap reads and text conversion are justified by ArrayJoin.Executes.
The domain of the prototype operations is restricted to fresh
ordinary objects, dense arrays and the exact literal method bodies.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorInner (remember privateKey)
open IteratorBox.Driver (core driver)

open IteratorTrace (arrayProto arrayObject)
open Iteration.Guard (Limit)
set_option exponentiation.threshold 4096

def valueOfId := IteratorFrom.initial.nodes.length
def toStringId := valueOfId + 1
def joinId := valueOfId + 2
def pushId := valueOfId + 3

def initial : Memory :=
  let h := {IteratorFrom.initial with nodes := IteratorFrom.initial.nodes ++ [func,func,func,func]}
  let h := h.setNode root {properties := [(key "valueOf",hidden valueOfId)]}
  let a := (arrayObject.put (key "toString") (hidden toStringId)).put (key "join") (hidden joinId)
  h.setNode arrayProto (a.put (key "push") (hidden pushId))

def noCalls : Calls Cell := fun _ _ _ h => stuck h

def joinOps : ArrayJoin.Ops Cell where
  base := ArraySearch.ordinary noCalls (fun _ _ => none) (fun h v => do
    let .primitive (.number n) := v | none
    return (.normal (ArraySearch.truncate n),h))
  text h v := do
    match v with
    | .primitive (.number n) => return (.normal (← NumberText.render n),h)
    | .primitive (.text s) => return (.normal s,h)
    | _ => none

def arrayText (h : Memory) (i : ObjectId) : Option Response := do
  guard (decide (staticRead h i (key "join") = some (.object joinId)))
  let (.normal s,t) ← ArrayJoin.invoke joinOps h (.object i) .undef 20 | none
  return (.normal (.primitive (.text s)),t)

theorem joined {h i out} (ok : arrayText h i = some out) :
    (∀ call, Get call h i (key "join") (.object i) h.nodes.length (.normal (.object joinId),h)) ∧
    ∃ s n, ArrayJoin.Executes joinOps h (.object i) .undef (.normal s,out.2) n ∧
      n ≤ 20 ∧ out.1 = .normal (.primitive (.text s)) := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,ran,eq⟩ := unpack rest
  cases exit with
  | normal s =>
    cases eq
    obtain ⟨n,steps,le⟩ := ArrayJoin.invoke_iff.mp ran
    exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded yes)),_,_,steps,le,rfl⟩
  | _ => cases eq

def inherited : Actions :=
  ⟨fun _ fn => fn == valueOfId || fn == toStringId,
   fun fn self args h => do
    let .object i := self | none
    guard args.isEmpty
    if fn == valueOfId then return (.normal self,h)
    if fn == toStringId then return ← arrayText h i
    none⟩

def literal (fn owner : ObjectId) (v : Datum) : Actions :=
  ⟨fun _ id => id == fn,
    fun _ self args h => do
      guard (decide (self = .object owner) && args.isEmpty)
      return (.normal (.primitive v),h)⟩

def context (a : Actions) : Iteration.Guard.Context Cell :=
  {IteratorBox.Driver.context a with parse := NumericText.toNumber}

def argument (a : Actions) (h : Memory) : Count → Option (Actions × V × Memory)
  | .plain n => some (a,.primitive (.number n),h)
  | .array xs => do
    let (v,t) ← IteratorFrom.literal h (.array xs)
    return (extend inherited a,v,t)
  | .method x v =>
    let (fn,t) := h.allocate func
    let (i,u) := t.allocate {prototype := some root,properties := [(key x,.fresh (.object fn))]}
    some (extend (literal fn i v) (extend inherited a),.object i,u)

def mode (takeOnly : Bool) : Method := if takeOnly then .take else .drop

def op (takeOnly : Bool) (k : Limit) : Iteration.Helper.Op :=
  if takeOnly then .take k else .drop k

def start (takeOnly : Bool) (a : Actions) (h : Memory) (i : ObjectId) (v : Count) :
    Option (ObjectId × Memory) := do
  guard (decide (staticRead h i (key (mode takeOnly).label) = some (.object (mode takeOnly).id)))
  let (b,arg,t) ← argument a h v
  let (.normal (some k,r),u) ← Iteration.Guard.enter (context b) .fixed .limit t arg (.object i) | none
  guard (!(data u).invalid)
  let (.normal (.object id),z) := IteratorTrace.createHelper u r (op takeOnly k) | none
  return (id,z)

theorem started {takeOnly a h i v id z} (ok : start takeOnly a h i v = some (id,z)) :
    Get (core a).call h i (key (mode takeOnly).label) (.object i) h.nodes.length
      (.normal (.object (mode takeOnly).id),h) ∧
    ∃ b arg t k r u, argument a h v = some (b,arg,t) ∧
      Iteration.Guard.Entered (context b) .fixed .limit t arg (.object i) (.normal (some k,r),u) ∧
      (data u).invalid = false ∧
      IteratorTrace.createHelper u r (op takeOnly k) = (.normal (.object id),z) := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨b,arg,t⟩,made,rest⟩ := unpack rest
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal pair =>
    obtain ⟨limit,r⟩ := pair
    cases limit with
    | none => cases rest
    | some k =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded found)) _,
        _,_,_,_,_,_,made,Iteration.Guard.enter_iff.mp ran,IteratorTrace.false_of_guard valid,rfl⟩
  | _ => cases rest

theorem nested (n : Nat) :
    Iteration.Helper.action ⟨⟨.drop (.finite (n+1)),0⟩,none⟩ = .stepOuter false ∧
    Iteration.Helper.action ⟨⟨.drop (.finite 0),0⟩,none⟩ = .stepOuter true ∧
    Iteration.Helper.action ⟨⟨.take (.finite 0),0⟩,none⟩ = .initialClose := ⟨rfl,rfl,rfl⟩
end JsProof.Test262.IteratorLimit
