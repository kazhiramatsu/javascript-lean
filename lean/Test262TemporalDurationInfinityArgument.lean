import Test262TemporalDurationInfinityOrigin
import Test262NumberCounter

/-!
A duration input field can be an infinity or a shared object with a
valueOf method. Two observations are independent. The numeric value
cannot be an integer and the lexical counter of the second loop is one
after conversion. Neither assertion depends on how later fields would
be converted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

structure Program where
  site : Site
  origin : Origin
  keys : List Part
  sign : Sign
  options : Bool
  deriving Lean.ToExpr

def Program.binding (p : Program) := p.origin.binding

def Program.subject (p : Program) : TemporalFraction.Program :=
  ⟨p.site,p.binding,p.keys,[decide (p.sign = .neg)]⟩

def permitsOptions (s : Site) :=
  match s.op with
  | .add | .subtract => decide (s.family ≠ Family.duration ∧ s.family ≠ Family.instant)
  | _ => false

def check (p : Program) :=
  TemporalFraction.check p.subject && (!p.options || permitsOptions p.site) && p.origin.allowed

def Checked (p : Program) :=
  TemporalFraction.Checked p.subject ∧ (p.options = true → permitsOptions p.site = true) ∧
    p.origin.allowed = true

variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {sign : Sign} {strict : Bool}
  {sym : SymbolId} {probe : Option NumberCounter.Method} {opt : Option Text}

theorem checked (ok : check p = true) : Checked p := by
  obtain ⟨prior,allowed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp prior
  refine ⟨TemporalFraction.checked first,?_,allowed⟩
  intro h
  rw [h] at second
  exact second

theorem nonintegral (s : Sign) : NumberOps.isInteger (.number s.number) = false := by
  cases s <;> decide

theorem cutoff (r : Realm) (w : World S) (sign : Sign) (rest) :
    TemporalFraction.gate r w sign.number rest = TemporalInvalid.raiseRange r w := by
  rw [TemporalFraction.gate,nonintegral]
  rfl

def input (sign : Sign) : Option NumberCounter.Method → V
  | none => .primitive (.number sign.number)
  | some q => .object q.owner

def Prepared (sign : Sign) (sym : SymbolId) (w : World S) : Option NumberCounter.Method → Prop
  | none => True
  | some q => NumberCounter.Ready q w ∧ q.result = sign.number ∧ q.symbol = sym

theorem Prepared.later (h : Prepared sign sym w probe) (e : w.extendsHeap t) :
    Prepared sign sym t probe := by
  cases probe with
  | none => trivial
  | some q => exact ⟨h.1.preserved e,h.2⟩

inductive Converted (sign : Sign) (sym : SymbolId) (w : World S) :
    Option NumberCounter.Method → NumberCounter.State → Prop where
  | direct : Converted sign sym w none NumberCounter.initial
  | hook {q st} : NumberCounter.Ready q w → q.result = sign.number → q.symbol = sym →
      NumberCounter.Converts q w NumberCounter.initial st → Converted sign sym w (some q) st

theorem Converted.exact (h : Converted sign sym w (some q) st) :
    st.binding = Number.ofNat 1 ∧ st.entries = 1 := by
  cases h with
  | hook ready _ _ run =>
    rw [NumberCounter.unique ready run]
    exact ⟨rfl,rfl⟩

theorem convert (ready : Prepared sign sym w probe) :
    ∃ st, Converted sign sym w probe st := by
  cases probe with
  | none => exact ⟨_,.direct⟩
  | some q => exact ⟨_,.hook ready.1 ready.2.1 ready.2.2 (NumberCounter.one ready.1)⟩

def Produces (r : Realm) (k : Part) (v : V) (opt : Option Text)
    (w : World S) (j : ObjectId) (more : List V) (t : World S) :=
  w.heap.node j = none ∧ j = w.heap.nodes.length ∧
  Supply r (w.push (entry r [] k v) none) opt more t ∧ Holds r t j [] k v

theorem produce (r : Realm) (w : World S) (k : Part) (v : V) (opt : Option Text) :
    ∃ j more t, Produces r k v opt w j more t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,blank,ext⟩ := World.push_state w (entry r [] k v) none
  have held : Holds r _ _ [] k v := ⟨node,blank⟩
  cases opt with
  | none => exact ⟨_,_,_,⟨fresh,rfl,.absent,held⟩,ext⟩
  | some x =>
    have next := World.push_preserves (w.push (entry r [] k v) none) (overflow r x) none
    exact ⟨_,_,_,⟨fresh,rfl,.present _,held.preserved next⟩,World.append ext next⟩

end JsProof.Test262.TemporalDurationInfinity
