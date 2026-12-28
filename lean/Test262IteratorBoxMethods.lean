import Test262IteratorBoxRealm

/-!
Use the same iterator routine with a custom Number iterator and a
strict observation accessor for String. The local observedType stays
in the heap between calls. Both paths are validated at source level,
including the original method identity before descriptor replacement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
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

open IteratorFrom (stringProto stringFn)
open IteratorShape (fromId)

def observedType : V → Option V
  | .object _ => some (str "object")
  | .primitive (.text _) => some (str "string")
  | _ => none

def observeGetter (h : Memory) (self : V) : Option Response := do
  let ty ← observedType self
  let actual ← localValue h "originalStringIterator"
  return (.normal actual,setLocal h "observedType" true ty)

theorem receiver_observed {h : Memory} {self out}
    (ok : observeGetter h self = some out) :
    ∃ ty actual, observedType self = some ty ∧
      localValue h "originalStringIterator" = some actual ∧ out.1 = .normal actual ∧
      localValue out.2 "observedType" = some ty := by
  obtain ⟨ty,hit,rest⟩ := unpack ok
  obtain ⟨actual,saved,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,hit,saved,rfl,rfl⟩

def installGetter (h : Memory) : Option Memory := do
  let saved ← staticRead h stringProto iteratorKey
  guard (decide (saved = .object stringFn))
  let t := setLocal (setLocal h "originalStringIterator" false saved) "observedType" true .undef
  let obj ← t.node stringProto
  let updated ← Objects.Properties.define obj iteratorKey {getter := some (some textGetter)}
  return t.setNode stringProto updated

theorem getter_set {h z} (ok : installGetter h = some z) :
    staticRead h stringProto iteratorKey = some (.object stringFn) ∧
    ∃ obj updated, h.node stringProto = some obj ∧
      Objects.Properties.Applied obj iteratorKey {getter := some (some textGetter)} updated ∧
      z.node stringProto = some updated := by
  obtain ⟨saved,hit,rest⟩ := unpack ok
  obtain ⟨_,yes,rest⟩ := unpack rest
  obtain ⟨obj,node,rest⟩ := unpack rest
  obtain ⟨updated,defined,eq⟩ := unpack rest
  cases eq
  cases of_decide_eq_true (guarded yes)
  exact ⟨hit,obj,updated,node,Objects.Properties.define_iff.mp defined,
    Heap.node_setNode node updated⟩

structure Mapper where
  id : ObjectId
  boxed : Bool
  input : Literal

def mapValue (m : Mapper) (h : Memory) (self : V) (args : List V) : Option Response := do
  let .primitive .undef := self | none
  let [_,.primitive (.number _)] := args | none
  if m.boxed then
    let (v,t) ← construct h m.input
    return (.normal v,t)
  return (.normal (.primitive m.input.value),h)

def actions (mode : Bool) (mapper : Option Mapper) : Driver.Actions :=
  ⟨fun _ fn => fn == numberEntries || fn == textGetter || mapper.any (fun m => m.id == fn),
   fun fn self args h => do
     if fn = numberEntries then
       guard args.isEmpty
       return ← generate mode h self
     if fn = textGetter then
       guard args.isEmpty
       return ← observeGetter h self
     let some m := mapper | none
     guard (decide (m.id = fn))
     mapValue m h self args⟩

theorem primitive_map (x : Literal) (h : Memory) (fn : ObjectId) (v : V) (count : Number) :
    mapValue ⟨fn,false,x⟩ h .undef [v,.primitive (.number count)] =
      some (.normal (.primitive x.value),h) := rfl

theorem rejects_primitive (ops : Hooks Cell) (x : Literal) (h : Memory) :
    Iteration.flattenable ops h cfg.symbol (.primitive x.value) = some (.typeError,h) := rfl

theorem number_fails (ops : Hooks Cell) (n : Number) (h : Memory) :
    Iteration.From.run ops cfg h (.primitive (.number n)) = some (.typeError,h) := rfl

def convert (mode : Bool) (h : Memory) (v : V) : Option (ObjectId × Memory) := do
  guard (decide (staticRead h iterCtor (key "from") = some (.object fromId)))
  let (.normal w,t) ← Iteration.From.run (Driver.core (actions mode none)) cfg h v | none
  guard (decide (staticRead t iterCtor (key "prototype") = some (.object iterProto)))
  guard (w.slot.isNone && !(data t).invalid)
  return (w.id,t)

theorem unwrapped {mode h v i t} (ok : convert mode h v = some (i,t)) :
    ∃ next, Iteration.From.Obtained (Driver.core (actions mode none)) cfg h v
      (.normal ⟨i,next⟩,t) ∧ Reach t i cfg.iterProto := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal w =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    have absent := (Bool.and_eq_true _ _).mp (guarded yes) |>.1
    obtain ⟨⟨done,s⟩,opened,exposed⟩ := Iteration.From.run_iff.mp ran
    cases done with
    | normal r =>
      rcases Iteration.From.preserves exposed with ⟨ok,id,_,state⟩ | ⟨_,_,_,kept⟩
      · rw [id,state]
        exact ⟨r.method,opened,ok⟩
      · rw [kept] at absent;cases absent
    | _ => cases exposed
  | _ => cases rest
end JsProof.Test262.IteratorBox
