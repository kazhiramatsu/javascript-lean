import Test262IteratorZipProxyCalls

/-!
Acquisition checks only construction. Capturing a throwing next
method or even undefined is allowed. Invoking a poison method
during construction marks a hard failure distinct from a genuine
TypeError raised by iterator acquisition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

def openLanes (keyed : Bool) (src : ObjectId) (opts : V) (h : Memory) :
    Option (Outcome State (List Zip.Lane)) := do
  let m := IteratorZip.method keyed
  guard (Indexed.read h ctor (key m.key) = some (.object m.id))
  let config ← Zip.configure hooks h (.object src) opts
  config.bind fun cfg t =>
    if keyed then (Zip.keyedLanes hooks access symbol cfg t).map (Outcome.map Prod.snd)
    else Zip.arrayLanes hooks symbol 20 cfg t

def expect (keyed refused : Bool) (src : ObjectId) (opts : V) (h : Memory) : Option Memory := do
  let (answer,t) ← openLanes keyed src opts h
  guard (!t.extra.failed)
  match answer with
  | .normal _ => guard (!refused); return t
  | .typeError => guard refused; return t
  | .throwValue _ => none

def Opened (keyed refused : Bool) (src : ObjectId) (opts : V) (h t : Memory) : Prop :=
  IteratorDraft.Installed (IteratorZip.method keyed) ∧ t.extra.failed = false ∧
    if refused then openLanes keyed src opts h = some (.typeError,t)
    else ∃ xs, openLanes keyed src opts h = some (.normal xs,t)

theorem opened {keyed refused src opts h t} (ok : expect keyed refused src opts h = some t) :
    Opened keyed refused src opts h t := by
  obtain ⟨⟨a,u⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,safe,ok⟩ := unpack ok
  have valid : u.extra.failed = false := by
    have yes := guarded safe
    cases h : u.extra.failed
    · rfl
    · rw [h] at yes;cases yes
  cases a with
  | throwValue => cases ok
  | normal xs =>
    cases refused with
    | false => cases ok;exact ⟨IteratorDraft.installed _,valid,xs,ran⟩
    | true => cases ok
  | typeError =>
    cases refused with
    | false => cases ok
    | true => cases ok;exact ⟨IteratorDraft.installed _,valid,ran⟩

def literal (h : Memory) (keyed : Bool) (keys : List String) (xs : List V) :
    Option (ObjectId × Memory) := do
  let obj ← IteratorZip.objectOf keyed (keys.map key) xs
  return h.allocate obj

def badCase (keyed : Bool) (h : Memory) (v : V) : Option Memory := do
  let (id,t) ← literal h keyed ["a"] [v]
  expect keyed true id .undef t

def rejected (keyed : Bool) : List V → Memory → Option Memory
  | [],h => some h
  | x::xs,h => do rejected keyed xs (← badCase keyed h x)

inductive Rejected (keyed : Bool) : List V → Memory → Memory → Prop where
  | nil : Rejected keyed [] h h
  | cons {id : ObjectId} (site : literal h keyed ["a"] [v] = some (id,t))
      (denied : Opened keyed true id .undef t s) (tail : Rejected keyed xs s u) :
      Rejected keyed (v::xs) h u

theorem reject_each {keyed bad h t} (ok : rejected keyed bad h = some t) :
    Rejected keyed bad h t := by
  induction bad generalizing h with
  | nil => cases ok; exact .nil
  | cons v xs ih =>
    obtain ⟨u,one,tail⟩ := unpack ok
    obtain ⟨⟨i,s⟩,site,ran⟩ := unpack one
    exact .cons site (opened ran) (ih tail)

def customTarget : Object :=
  {root with properties := [(.symbol symbol,.fresh Fn.method.value),
    (nextKey,.fresh Fn.advance.value),(returnKey,.fresh Fn.leave.value)]}

def custom (h : Memory) (elements : ObjectId) (name : Text)
    (start : Option Text) (advance : Text) (close : Option Text) :
    Option (ObjectId × Memory) := do
  guard (Indexed.read h elements (key "values") = some (.object valuesId))
  let (c,h) := cursor h elements
  let (target,h) := h.allocate customTarget
  let (id,h) := proxy h target (.flat name)
  return (id,{h with extra := {h.extra with custom := some ⟨id,c,start,advance,close⟩}})

def originals (h : Memory) : ObjectId × ObjectId × Memory :=
  let (a,h) := h.allocate {root with properties := [
    (nextKey,.fresh Fn.bomb.value),(returnKey,.fresh Fn.bomb.value)]}
  let (b,h) := h.allocate (root.put (.symbol symbol) (.fresh Fn.wrap.value))
  (a,b,{h with extra := {h.extra with inner := some a}})

def style (keyed : Bool) (name : Text) := if keyed then Style.record name else Style.flat name

def group (keyed : Bool) (a b : ObjectId) (labels : Labels) (advance : Text) (h : Memory) :
    Option (ObjectId × Memory) := do
  let (i,h) := proxy h a (style keyed labels.first)
  let (j,h) := proxy h b (style keyed labels.second)
  let (z,h) := h.allocate (if keyed then root else {})
  let (k,h) := proxy h z (style keyed labels.third)
  let (items,h) ← literal h keyed ["a","b","c"] [.object i,.object j,.object k]
  if keyed then return proxy h items (.record labels.outer)
  custom h items labels.outer none advance none

def nullCase (keyed : Bool) (h : Memory) : Option Memory :=
  if keyed then some h else
    let (i,t) := h.allocate {}
    expect false true i .undef t

def parameters (keyed : Bool) (bad : List V) (labels : Labels) (advance : Text) :
    Option (ObjectId × Memory) := do
  let (a,b,h) := originals initial
  let h ← nullCase keyed h
  let (src,h) ← literal h keyed ["a","b"] [.object a,.object b]
  let h ← expect keyed false src .undef h
  let h ← rejected keyed bad h
  group keyed a b labels advance h

def optionSite (trial : Trial) (h : Memory) : ObjectId × Memory :=
  let (opts,t) := h.allocate {root with properties := [
    (Zip.modeKey,.accessor (some Fn.mode.id) none true true),
    (Zip.paddingKey,.accessor (some Fn.padding.id) none true true)]}
  (opts,{t with extra := {t.extra with log := [], trial := some (opts,trial)}})

def trials (id : ObjectId) : List Trial → Memory → Bool
  | [],_ => true
  | q::qs,h =>
    let (opts,t) := optionSite q h
    match expect true false id (.object opts) t with
    | none => false
    | some u => decide (u.extra.log.reverse = q.expected) && trials id qs u

def emptyProxy (keysTag : Text) : ObjectId × Memory :=
  let (target,h) := initial.allocate root
  proxy h target (.keys keysTag)

def verify : Program → Bool
  | .inputs keyed bad labels advance expected =>
    match parameters keyed bad labels advance with
    | none => false
    | some (src,h) =>
      match expect keyed false src .undef h with
      | none => false
      | some t => decide (t.extra.log.reverse = expected)
  | .options keysTag tests =>
    let (id,h) := emptyProxy keysTag
    trials id tests h

end JsProof.Test262.IteratorZipProxy
