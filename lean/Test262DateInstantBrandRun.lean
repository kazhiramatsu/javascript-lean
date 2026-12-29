import Test262DateInstantRealm
import Test262DateBrandCalls

/-!
Capture the actual Date method once. A missing [[DateValue]] rejects
each call before any implementation of NumberToBigInt could be used.
Allocations for argument expressions and exceptions are carried forward.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateInstantBrand
open Objects Objects.Dates
open GeneratorMeta (V str ascii)
open DateInstantRealm

inductive Receiver where
  | common (x : DateBrand.Receiver)
  | function | prototype
  deriving Lean.ToExpr

structure Call where
  receiver : Receiver
  typeError : Bool
  deriving Lean.ToExpr

structure Program where
  symbol : Bool
  expected : Values.Text
  calls : List Call
  deriving Lean.ToExpr

def check (p : Program) :=
  decide (p.expected = ascii "function") && !p.calls.isEmpty && p.calls.all Call.typeError

inductive Evaluated (w : W) (v : V) : Receiver → V → W → Prop where
  | common : DateBrand.Evaluated realm w v x self t → Evaluated w v (.common x) self t
  | function : Evaluated w v .function (.object w.heap.nodes.length)
      (w.push (DateBrand.closure realm) none)
  | prototype : IntrinsicOwn.Reads w.heap realm.ctor (GeneratorMeta.key "prototype")
      (.object realm.proto) → Evaluated w v .prototype (.object realm.proto) w

theorem evaluated {w : W} {v : V} (a : Ready w) (h : DateBrand.Bare w v) (x : Receiver) :
    ∃ self t, Evaluated w v x self t ∧ w.extendsHeap t ∧ t.slot self = none := by
  cases x with
  | common x =>
    obtain ⟨self,t,ev,keep,missing⟩ := DateBrand.evaluated realm x h
    exact ⟨self,t,.common ev,keep,missing⟩
  | function =>
    obtain ⟨_,node,slot,pres⟩ := w.pushed (DateBrand.closure realm) none
    exact ⟨_,_,.function,pres,(DateBrand.Bare.plain node slot).empty⟩
  | prototype =>
    obtain ⟨_,node,_⟩ := a.slot
    exact ⟨_,_,.prototype a.capture.1,w.refl,(DateBrand.Bare.plain node a.base.bare).empty⟩

inductive Attempts (v : V) : W → List Call → W → Prop where
  | done : Attempts v w [] w
  | next {w u t final : W} {self : V} {x : Call} {xs : List Call} :
    Loaded w → Evaluated w v x.receiver self u →
    DateBrand.Rejected u self [] → x.typeError = true →
    DateRealm.Caught realm u t → Attempts v t xs final → Attempts v w (x::xs) final

theorem attempts {w : W} {v : V} {xs : List Call} (a : Ready w) (h : DateBrand.Bare w v)
    (ok : xs.all Call.typeError = true) :
    ∃ t, Attempts v w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,w.refl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨self,u,ev,first,missing⟩ := evaluated a h x.receiver
    obtain ⟨t,caught,later⟩ := DateRealm.caught (a.keep first).base
    have keep := World.append first later
    obtain ⟨last,more,final⟩ := ih (a.keep keep) (h.keep keep) ok.2
    exact ⟨last,.next a.loaded ev (fun _ => (rejected_iff []).mpr missing)
      ok.1 caught more,World.append keep final⟩

def Verified (strict : Bool) (p : Program) :=
  p.calls.isEmpty = false ∧ ∀ (w : W) (seed : SymbolId), Ready w →
    Captured w ∧ IntrinsicType.typeOf realm.calls (.object fn) = .primitive (.text p.expected) ∧
      ∃ v t u, DateBrand.Saved strict realm seed w p.symbol v t ∧
        Attempts v t p.calls u ∧ w.extendsHeap u

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.2,?_⟩
  intro w seed a
  obtain ⟨v,t,saved,keep,bare⟩ := DateBrand.saved strict realm seed w p.symbol
  obtain ⟨u,run,final⟩ := attempts (a.keep keep) bare ok.2
  refine ⟨a.capture,?_,v,t,u,saved,run,World.append keep final⟩
  rw [ok.1.1]
  exact a.capture.2.2.1

end JsProof.Test262.DateInstantBrand
