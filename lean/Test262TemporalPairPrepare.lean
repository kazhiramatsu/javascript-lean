import Test262TemporalPairLabel

/-!
The remaining six constants were reserved on entry. Initialize the
two ISO objects in order, preserving the ordinary dates, their
calendar marks and the local bindings at each step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBoundary (Block)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem waiting (kind : c.p.kind ≠ .yearMonth)
    (h : Checks strict r c s target e w a g t b) : Pending g Locals.extra := by
  obtain ⟨_,i,_,_,_,j,_,_,_,_,_,_,_,_,_,_,_,_,last,_⟩ := h
  rw [last,show (c.p.kind == .yearMonth) = false from beq_eq_false_iff_ne.mpr kind]
  refine ⟨rfl,?_⟩
  intro k mem
  simp only [Locals.extra,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def results (week : Bool) := if week then "resultWeeks" else "resultDays"

def pairKeys (week : Bool) := [key (results week),key (results week ++ "ISO")]

structure Both (r : Host) (c : Context) (s : Slot) (e : Env) (w : World S)
    (a : Calendars) (i j : ObjectId) : Prop where
  first : Marked r c s.first none w a i
  second : Marked r c s.second none w a j
  left : bound e (key "oneISO") (.object i)
  right : bound e (key "twoISO") (.object j)

def Prepare (strict : Bool) (r : Host) (c : Context) (s : Slot) (outer e : Env)
    (w : World S) (a : Calendars) (i j : ObjectId) (g : Env) (t : World S) (b : Calendars) :=
  ∃ m l f,
    outer.read (.script strict) (key "one") = some (.object s.left) ∧
    WithISO strict r c s.first s.left w a i m l ∧
    Initialized (.script strict) e (key "oneISO") (.object i) f ∧
    outer.read (.script strict) (key "two") = some (.object s.right) ∧
    WithISO strict r c s.second s.right m l j t b ∧
    Initialized (.script strict) f (key "twoISO") (.object j) g

theorem prepared {outer : Env} (block : Block strict target s.bindings outer)
    (full : Full r c.p w) (kind : c.p.kind ≠ .yearMonth)
    (src : Source r c s w a) (pending : Pending e Locals.extra) :
    ∃ i j g t b, Prepare strict r c s outer e w a i j g t b ∧ Growth w a t b ∧
      Both r c s g t b i j ∧ Pending g (pairKeys true ++ pairKeys false) := by
  obtain ⟨i,m,l,one,wm⟩ := withISO (c := c) strict full kind src.left src.first
  obtain ⟨f,left,more⟩ := pending.start (.script strict) (.object i)
  obtain ⟨j,t,b,two,mt⟩ := withISO (c := c) strict (full.keep wm.kept) kind
    (wm.extension.slots src.right) src.second
  obtain ⟨g,right,rest⟩ := more.start (.script strict) (.object j)
  exact ⟨i,j,g,t,b,
    ⟨m,l,f,(block.read _ _ (.head _)).1,one,left,
      (block.read _ _ (.tail _ (.head _))).1,two,right⟩,wm.trans mt,
    ⟨one.output.held.keep mt,two.output.held,right.keeps left.now,right.now⟩,rest⟩

end JsProof.Test262.TemporalPair
