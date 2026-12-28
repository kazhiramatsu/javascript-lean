import Test262IteratorTraceChain

/-!
Values and close counters live in the same lexical environment used
by method calls. A successful throws assertion always checks the
expected error constructor. Primitive equality uses the canonical
SameValue domain and distinguishes positive and negative zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

structure State where
  heap : Memory := initial

def reserve (h : Memory) (b : Binding) (x : String) : Option Bool :=
  match b,(data h).locals.lookup x with
  | .constant,none => some false
  | .mutable,none | .update,some (true,_) => some true
  | _,_ => none

def assign (s : State) (b : Binding) (x : String) (e : Expression) : Option State := do
  let writable ← reserve s.heap b x
  let (.normal v,t) ← evaluate s.heap e | none
  return ⟨setLocal t x writable v⟩

def Assigned (s z : State) (b : Binding) (x : String) (e : Expression) :=
  ∃ w v t, reserve s.heap b x = some w ∧ Evaluated s.heap e (.normal v,t) ∧
    z = ⟨setLocal t x w v⟩

theorem assign_iff {s b x e z} : assign s b x e = some z ↔ Assigned s z b x e := by
  constructor
  · intro ok
    obtain ⟨w,endAt,rest⟩ := unpack ok
    obtain ⟨⟨exit,t⟩,got,eq⟩ := unpack rest
    cases exit with
    | normal v =>
      cases eq
      exact ⟨w,v,t,endAt,eval_iff.mp got,rfl⟩
    | _ => cases eq
  · rintro ⟨_,_,_,reserved,ran,rfl⟩
    exact repack reserved (repack (eval_iff.mpr ran) rfl)

def found (h : Memory) (msg : Option String) : Objects.Completion V → Bool
  | .normal _ => msg.isNone
  | .typeError => decide (msg = some "TypeError")
  | .throwValue (.object i) =>
    match msg with
    | none => false
    | some x => match IteratorPlan.initial.extra.errors.lookup x with
      | some ctor => decide (staticRead h i (key "constructor") = some (.object ctor))
      | none => false
  | _ => false

theorem constructor_observed {h x i} (ok : found h (some x) (.throwValue (.object i)) = true) :
    ∃ id, IteratorPlan.initial.extra.errors.lookup x = some id ∧
      Get call h i (key "constructor") (.object i) h.nodes.length (.normal (.object id),h) := by
  unfold found at ok
  dsimp only at ok
  split at ok
  next id known => exact ⟨id,known,IteratorPlan.static_get (of_decide_eq_true ok) call⟩
  · cases ok

def observe (s : State) (e : Expression) (expected : Option String) : Option State := do
  let (exit,t) ← evaluate s.heap e
  guard (found t expected exit)
  return ⟨t⟩

def Observed (s z : State) (e : Expression) (expected : Option String) :=
  ∃ exit, Evaluated s.heap e (exit,z.heap) ∧ found z.heap expected exit = true

theorem observe_iff {s e expected z} :
    observe s e expected = some z ↔ Observed s z e expected := by
  constructor
  · intro ok
    obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack ok
    obtain ⟨_,hit,eq⟩ := unpack rest
    cases eq
    exact ⟨exit,eval_iff.mp ran,guarded hit⟩
  · rintro ⟨exit,ran,hit⟩
    refine repack (eval_iff.mpr ran) ?_
    have yes : (guard (found z.heap expected exit) : Option Unit) = some () := by
      rw [hit];rfl
    exact repack yes rfl

def read (h : Memory) (x : String) (field : Option String) : Option V := do
  let v ← localValue h x
  match field with
  | none => return v
  | some f =>
    let .object i := v | none
    staticRead h i (key f)

theorem field_observed {h x f v} (ok : read h x (some f) = some v) :
    ∃ i, localValue h x = some (.object i) ∧
      Get call h i (key f) (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨w,base,got⟩ := unpack ok
  cases w with
  | object i => exact ⟨i,base,IteratorPlan.static_get got call⟩
  | _ => cases got

def same (s : State) (x : String) (field : Option String) (v : Datum) : Option State := do
  guard (decide (read s.heap x field = some (.primitive v)))
  return s

theorem same_iff {s z x f v} :
    same s x f v = some z ↔ read s.heap x f = some (.primitive v) ∧ z = s := by
  constructor
  · intro ok
    obtain ⟨_,hit,eq⟩ := unpack ok
    cases eq
    exact ⟨of_decide_eq_true (guarded hit),rfl⟩
  · rintro ⟨hit,rfl⟩
    rw [same,decide_eq_true hit];rfl

def declareGenerator (h : Memory) (xs : List Datum) : Option State := do
  guard ((data h).generator.isNone)
  return ⟨save h {(data h) with generator := some xs}⟩

def run (s : State) : Command → Option State
  | .define cls => (define s.heap cls).map State.mk
  | .generator xs => declareGenerator s.heap xs
  | .assign b x e => assign s b x e
  | .observe e expected => observe s e expected
  | .same x f v => same s x f v

def Step (s z : State) : Command → Prop
  | .define cls => (define s.heap cls).map State.mk = some z
  | .generator xs => declareGenerator s.heap xs = some z
  | .assign b x e => Assigned s z b x e
  | .observe e expected => Observed s z e expected
  | .same x f v => read s.heap x f = some (.primitive v) ∧ z = s

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd <;> first | exact assign_iff | exact observe_iff | exact same_iff | rfl
end JsProof.Test262.IteratorTrace
