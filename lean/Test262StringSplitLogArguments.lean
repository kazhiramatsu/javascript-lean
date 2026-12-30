import Test262StringSplitLogRealm

/-! Create the argument object literals from left to right. Each concise
method is a fresh function and an own writable data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)
open Conversion (Hint)

structure Site where
  owner : ObjectId
  fn : ObjectId
  deriving DecidableEq

structure Sites where
  log : ObjectId
  delimiter : Site
  bound : Site

def Sites.atHint (s : Sites) : Hint → Site
  | .string => s.delimiter
  | .number => s.bound

def Program.note (p : Program) : Hint → Text
  | .string => p.delimiterNote
  | .number => p.limitNote

def Program.answer (p : Program) : Hint → Datum
  | .string => .text p.delimiter
  | .number => .number (.ofNat p.limit)

def fnObj := proto base

def build (hint : Hint) (h : World) : Site × World :=
  let (i,u) := h.allocate (proto 0)
  let (f,t) := u.allocate fnObj
  (⟨i,f⟩,t.setNode i ((proto 0).put hint.first (.fresh (.object f))))

def Built (hint : Hint) (h : World) (site : Site) (t : World) :=
  ∃ a b, h.allocate (proto 0) = (site.owner,a) ∧ h.node site.owner = none ∧
    a.allocate fnObj = (site.fn,b) ∧ a.node site.fn = none ∧
    b.node site.owner = some (proto 0) ∧ t = b.setNode site.owner
      ((proto 0).put hint.first (.fresh (.object site.fn)))

theorem built (h : World) (hint : Hint) : Built hint h (build hint h).1 (build hint h).2 :=
  ⟨_,_,rfl,h.allocate_fresh (proto 0),rfl,(h.allocate (proto 0)).2.allocate_fresh fnObj,
    Heap.allocate_preserves (h.node_allocate (proto 0)) fnObj,rfl⟩

def arguments (i : ObjectId) (h : World) :=
  let (a,t) := build .string h
  let (b,v) := build .number t
  (Sites.mk i a b,v)

structure Prepared (i : ObjectId) (p : Program) (h : World) (s : Sites) (t : World) : Prop where
  lookup : ∃ u v, StringSplit.Lookup h splitKey splitFn (text p.subject) u ∧
    Built .string u s.delimiter v ∧ Built .number v s.bound t
  log : s.log = i
  names : s.delimiter.fn ≠ s.bound.fn

def prepare (i : ObjectId) (p : Program) (h : World) : Option (Sites × World) := do
  let (.normal f,u) ← StringSplit.lookup h (text p.subject) splitKey | none
  guard (decide (f = splitFn))
  let (s,t) := arguments i u
  guard (decide (s.delimiter.fn ≠ s.bound.fn))
  return (s,t)

theorem prepared (ok : prepare i p h = some (s,t)) : Prepared i p h s t := by
  obtain ⟨_,found,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next f u =>
    obtain ⟨_,same,c⟩ := Assign.bind_some_iff.mp b
    rw [of_decide_eq_true (GeneratorMeta.guarded same)] at found
    obtain ⟨_,distinct,done⟩ := Assign.bind_some_iff.mp c
    cases done
    exact ⟨⟨u,_,StringSplit.looked found,built u .string,built _ .number⟩,
      rfl,of_decide_eq_true (GeneratorMeta.guarded distinct)⟩
  next => cases b

end JsProof.Test262.StringSplitLog
