import Test262IteratorZipSyntax

/-!
Array values, helper methods and fresh literal iterator objects. The
ordinary methods are on a strict, non-overlapping set of names. The
closure table is private and preserves receiver identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def root := Object.mk (some 0) true []
def routine : Object := {prototype := some 1}

def initial : Memory :=
  let h : Memory := ⟨IteratorDraft.realm.nodes,⟨.suspendedStart,{}⟩⟩
  let array : Object := {root with properties := [
    hidden "values" (.object valuesId) true,(.symbol symbol,.data (.object valuesId) true false true)]}
  let cursor : Object := {prototype := some IteratorDraft.base,properties := [
    hidden "next" (.object cursorNext) true]}
  let helper : Object := {prototype := some IteratorDraft.base,properties := [
    hidden "next" (.object (requestFn .next)) true,hidden "return" (.object (requestFn .leave)) true]}
  let h := (h.setNode arrayProto array).setNode arrayIterProto cursor
  {h with nodes := h.nodes ++ [routine,root,root,helper,routine,routine]}

def install (h : Memory) (name : String) (source : Source) : Memory :=
  let (nf,s) := h.allocate routine
  let (rf,s) := s.allocate routine
  let (id,t) := s.allocate {root with properties := [
    (nextKey,.fresh (.object nf)),(returnKey,.fresh (.object rf))]}
  let d := data t
  save t {d with vars := (name,id)::d.vars, methods :=
    (nf,⟨id,false,source⟩)::(rf,⟨id,true,source⟩)::d.methods}

def setup : List (String × Source) → Memory → Option Memory
  | [],h => some h
  | (name,spec)::rest,h => do
    guard (find name (data h).vars).isNone
    setup rest (install h name spec)

def objectOf (useKeys : Bool) (ks : List Key) (vs : List V) : Option Object :=
  if useKeys then Zip.fields ks vs root else Arrays.literal (some arrayProto) (vs.map some)

def optionOf (mode : OptionMode) (h : Memory) : V × Memory :=
  match mode with
  | .absent => (.undef,h)
  | .text text =>
    let (i,t) := h.allocate {root with properties := [(Zip.modeKey,.fresh (.primitive (.text text)))]}
    (.object i,t)

def arguments (input : Input) (h : Memory) : Option (ObjectId × V × Memory) := do
  let entries ← input.refs.mapM fun (name,localName) => do
    let i ← find localName (data h).vars
    return (key name,Objects.Value.object i)
  let obj ← objectOf input.keyed (entries.map Prod.fst) (entries.map Prod.snd)
  let (id,t) := h.allocate obj
  let (opt,u) := optionOf input.mode t
  return (id,opt,u)

def stuck (h : Memory) : Answer :=
  (.typeError,save h {data h with invalid := true})

def log (h : Memory) (msg : Text) : Memory :=
  save h {data h with log := msg :: (data h).log}

def answer (h : Memory) : Reply → Answer
  | .empty => (.normal .undef,h)
  | .plain =>
    let (id,t) := h.allocate root
    (.normal (.object id),t)
  | .result done value =>
    let (id,t) := IteratorResult.create h 0 value done
    (.normal (.object id),t)
  | .raises .typeError => (.typeError,h)
  | .raises error =>
    let p := match error with | .expected => expectedProto | _ => testProto
    let (id,t) := h.allocate {prototype := some p}
    (.throwValue (.object id),t)

def read (h : Memory) (i : ObjectId) (k : Key) := Indexed.read h i k

def doneResult (h : Memory) (result : V) (v : V) (done : Bool) : Bool :=
  match result with
  | .object i =>
    decide (read h i IteratorResult.valueKey = some v) &&
    decide (read h i IteratorResult.doneKey = some (flag done))
  | _ => false

def invokes (h : Memory) (q : Request) : Bool :=
  match (data h).helper with
  | none => false
  | some i => decide (read h i (requestKey q) = some (.object (requestFn q)))

theorem starts :
    (initial.node helperProto).map Object.prototype = some (some IteratorDraft.base) ∧
    read initial arrayProto (.symbol symbol) = some (.object valuesId) ∧
    read initial arrayIterProto nextKey = some (.object cursorNext) :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.IteratorZip
