import Test262IteratorForeign

/-! The same plain iterator is independently wrapped by both realms.
Its next method returns the arguments object's length. Its return
method constructs and throws an instance of the local Error subclass.
The unrelated throw property is present but never selected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorForeignWrapper
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root data allocate stuck)
open IteratorShape (ordinaryFunction)
open IteratorForeign (Read access)
open IteratorRealmResult (convert ObtainedFrom obtained)
open Iteration.From (Handle)
open IteratorResult (valueKey doneKey)
open ArrayCallback (argumentRecord argument_length indexValue)

def localError := IteratorForeign.home.nodes.length
def errorProto := localError + 1
def nextFn := localError + 2
def returnFn := localError + 3
def throwFn := localError + 4
def iterator := localError + 5

def source : Object := {prototype := some root,properties :=
  [(Keyed.Constructor.nextKey,.fresh (.object nextFn)),
   (Assignment.Closing.returnKey,.fresh (.object returnFn)),
   (key "throw",.fresh (.object throwFn))]}

def initial : Memory :=
  let ctor := IteratorPlan.ctorObject errorProto (some 13)
  let proto : Object := {prototype := some 14,properties := [(key "constructor",IteratorPlan.hidden localError)]}
  let h := IteratorForeign.home
  {h with nodes := h.nodes ++ [ctor,proto,ordinaryFunction,ordinaryFunction,ordinaryFunction,source]}

theorem local_error_base :
    access initial 13 (key "prototype") (.object 14) = true ∧
    access initial localError (key "prototype") (.object errorProto) = true ∧
    access initial errorProto (key "constructor") (.object localError) = true :=
  ⟨rfl,rfl,rfl⟩

structure Pair where
  localWrap : Handle
  foreign : Handle

def record : Iteration.Record := ⟨iterator,.object nextFn⟩

def saved : Option Iteration.Record → Bool
  | none => false
  | some r => decide (r.iterator = iterator ∧ r.method = .object nextFn)

theorem saved_record {x} (ok : saved x = true) : x = some record := by
  cases x with
  | none => cases ok
  | some r =>
    rw [saved] at ok
    obtain ⟨i,fn⟩ := of_decide_eq_true ok
    change some (⟨r.iterator,r.method⟩ : Iteration.Record) = some record
    rw [i,fn]
    rfl

def setup : Option (Pair × Memory) := do
  let (a,t) ← convert initial iterator .main
  let (b,u) ← convert t iterator .guest
  guard (decide (a.id ≠ b.id))
  guard (saved a.slot)
  guard (saved b.slot)
  return (⟨a,b⟩,u)

def Wrapped (p : Pair) (u : Memory) :=
  ∃ t, ObtainedFrom initial iterator .main p.localWrap t ∧
    ObtainedFrom t iterator .guest p.foreign u ∧ p.localWrap.id ≠ p.foreign.id ∧
    p.localWrap.slot = some record ∧ p.foreign.slot = some record

theorem wrapped {p u} (ok : setup = some (p,u)) : Wrapped p u := by
  unfold setup at ok
  obtain ⟨⟨a,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,v⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,distinct,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,right,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨t,obtained first,obtained second,of_decide_eq_true (guarded distinct),
    saved_record (guarded left),saved_record (guarded right)⟩

def answer (done : Bool) (length : V) : Object := {prototype := some root,properties :=
  [(doneKey,.fresh (IteratorClosure.on done)),(valueKey,.fresh length)]}

def arity (done : Bool) (h : Memory) (args : List V) : Response :=
  match (argumentRecord root args).own Assign.lengthKey with
  | some (.data length ..) => allocate h (answer done length)
  | _ => stuck h

theorem arity_eq (done : Bool) (h : Memory) (args : List V) :
    arity done h args = allocate h (answer done (indexValue args.length)) := by
  rw [arity,argument_length]

def raise (h : Memory) : Response :=
  match IteratorTrace.instanceOf h localError with
  | some (i,t) => (.throwValue (.object i),t)
  | none => stuck h

theorem raised {h i t} (ok : raise h = (.throwValue (.object i),t)) :
    ∃ p, IteratorPlan.staticRead h localError (key "prototype") = some (.object p) ∧
      h.node i = none ∧ t.node i = some {prototype := some p} := by
  unfold raise at ok
  split at ok
  next hit => cases ok; exact IteratorTrace.instanceOf_fresh hit
  · cases ok

def call (done : Bool) : Calls Cell := fun fn self args h =>
  if self = .object iterator then
    if fn = nextFn then arity done h args
    else if fn = returnFn then raise h
    else stuck h
  else stuck h

def hooks (done : Bool) : Assignment.Closing.Hooks Cell :=
  ⟨call done,fun _ fn => fn == nextFn || fn == returnFn || fn == throwFn⟩

end JsProof.Test262.IteratorForeignWrapper
