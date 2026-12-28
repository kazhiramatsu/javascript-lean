import Test262IteratorFromCollect

/-!
Primitive rejection, generators, captured forwarding functions and
iterator method fallback. No action is taken on a non-callable
iterator property beyond checking the resulting TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

def each {α : Type} (run : Memory → α → Option Memory) : Memory → List α → Option Memory
  | h,[] => some h
  | h,x::xs => do each run (← run h x) xs

inductive Executed {α : Type} (run : Memory → α → Option Memory) :
    Memory → List α → Memory → Prop where
  | done : Executed run h [] h
  | next : run h x = some t → Executed run t xs z → Executed run h (x::xs) z

theorem each_iff {α : Type} {run : Memory → α → Option Memory} {h xs z} :
    each run h xs = some z ↔ Executed run h xs z := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok; exact .done
    | cons x xs ih =>
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .next hit (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ rest => exact repack first rest

def conversion (h : Memory) (x : Conversion) : Option Memory := do
  let (v,t) ← literal h x.input
  let (out,z) ← convert {} iterCtor t v
  match out,x.fails with
  | .normal _,false | .typeError,true => some z
  | _,_ => none

theorem converted_input {h x z} (ok : conversion h x = some z) :
    ∃ v t, literal h x.input = some (v,t) ∧
      ((x.fails = true ∧ Iteration.From.Returned (hooks {}) cfg t v (.typeError,z)) ∨
       (x.fails = false ∧ ∃ w, Iteration.From.Returned (hooks {}) cfg t v (.normal w,z))) := by
  obtain ⟨⟨v,t⟩,input,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,rest⟩ := unpack rest
  refine ⟨v,t,input,?_⟩
  have step := (converted ran).2.2.1
  cases status <;> cases flag : x.fails <;> rw [flag] at rest <;> cases rest
  · exact .inr ⟨rfl,_,step⟩
  · exact .inl ⟨rfl,step⟩

def comparison (h : Memory) (c : Comparison) : Option Memory := do
  let (v,t) ← literal h c.input
  let (w,z) ← make {} t v
  compare {} z w c.values

theorem compared_input {h c z} (ok : comparison h c = some z) :
    ∃ v t w u r a i, literal h c.input = some (v,t) ∧
      Iteration.From.Obtained (hooks {}) cfg t v (.normal r,a) ∧
      Iteration.From.Exposed cfg a r (.normal w,u) ∧ BuiltArray {} u w i z ∧
      IteratorStream.readArray z i = some (c.values.map Value.primitive) := by
  obtain ⟨⟨v,t⟩,input,rest⟩ := unpack ok
  obtain ⟨⟨w,u⟩,got,run⟩ := unpack rest
  obtain ⟨r,a,opened,exp⟩ := made got
  obtain ⟨i,filled,values⟩ := compared run
  exact ⟨v,t,w,u,r,a,i,input,opened,exp,filled,values⟩

def simply (h : Memory) (_self : V) (g : Source) : Option Memory := do
  let (v,t) ← IteratorStream.instantiate h g
  let (_,z) ← make {} t v
  return z

theorem receiver_ignored (h : Memory) (v : V) (g : Source) :
    simply h v g = simply h (.object iterCtor) g := rfl

def callableScript (g : Source) (v : Datum) : Option Memory := do
  let t ← simply initial (.object iterCtor) g
  simply t (.primitive v) g

def target (h : Memory) (code : User) (symbols : List (Key × Descriptor)) : Env × V × Memory :=
  let (id,t) := h.allocate func
  let (i,z) := t.allocate {prototype := some root,properties := symbols ++ [(nextKey,.fresh (.object id))]}
  (one id code,.object i,z)

def forward (h : Memory) (g : Source) (value : Option Datum) : Option (Env × V × Memory) := do
  let (.object n,t) ← IteratorStream.instantiate h g | none
  let slot := match value with
    | none => []
    | some d => [(IteratorStream.iteratorKey,Descriptor.fresh (.primitive d))]
  return target t (.forward n) slot

def fallback (g : Source) (h : Memory) (c : Fallback) : Option Memory := do
  let (env,v,t) ← forward h g (some c.symbol)
  match c.expected with
  | some xs =>
    let (w,z) ← make env t v
    compare env z w xs
  | none =>
    let (.typeError,z) ← convert env iterCtor t v | none
    return z

theorem failure_is_observed {g h} {c : Fallback} {z} (err : c.expected = none) (ok : fallback g h c = some z) :
    ∃ env v t, forward h g (some c.symbol) = some (env,v,t) ∧
      Iteration.From.Returned (hooks env) cfg t v (.typeError,z) := by
  rw [fallback,err] at ok
  obtain ⟨⟨env,v,t⟩,ready,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,eq⟩ := unpack rest
  cases status <;> cases eq
  exact ⟨env,v,t,ready,(converted ran).2.2.1⟩

def forwards (g : Source) (xs : List Datum) : Option Memory := do
  let (env,v,t) ← forward initial g none
  let (w,z) ← make env t v
  compare env z w xs
end JsProof.Test262.IteratorFrom
