import ObjectIntlMathRangeResult
import ObjectIntlBound

/-!
ECMA-402 §16.3.2–3. The cached format function remembers the NumberFormat receiver. formatToParts checks the explicit receiver. Missing arguments become undefined before mathematical conversion. All completed calls thread callback effects to their rendering continuations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.MathSingle
open Values (Text)
open MathRange (Amount Pieces Converted convert)
open Bound (State)

variable {S A : Type} {ops : Strings.Ops S} {h t : Heap S}
  {slots : Slots} {i : ObjectId} {vs : List Value}

def normalized (ops : Strings.Ops S) (h : Heap S) (vs : List Value)
    (k : Amount → Heap S → Option (Outcome S A)) :=
  Outcome.after (convert ops h (vs.headD .undef)) k

def run (parts : Bool) (slots : Slots) (i : ObjectId) (ops : Strings.Ops S)
    (h : Heap S) (vs : List Value) (k : Amount → Heap S → Option (Outcome S A)) :=
  if parts then enter slots Service.number.name (.object i) vs h
    fun _ args u => normalized ops u args k
  else normalized ops h vs k

def Received (parts : Bool) (slots : Slots) (i : ObjectId) (ops : Strings.Ops S)
    (h : Heap S) (vs : List Value) (a : Amount) (t : Heap S) :=
  ∀ (A : Type) (k : Amount → Heap S → Option (Outcome S A)), run parts slots i ops h vs k = k a t

theorem ready (ok : slots i Service.number.name = true) (parts : Bool)
    (k : Amount → Heap S → Option (Outcome S A)) :
    run parts slots i ops h vs k = normalized ops h vs k := by
  cases parts
  · rfl
  · rw [run,ite_eq_left rfl,accepts ok]

theorem received (ok : slots i Service.number.name = true)
    (value : Converted ops h (vs.headD .undef) (.normal a,t)) (parts) :
    Received parts slots i ops h vs a t := by
  intro A k
  rw [ready ok,normalized,MathRange.convert_iff.mpr value];rfl

theorem rejected (ok : slots i Service.number.name = true)
    (parts) (id : SymbolId) (k : Amount → Heap S → Option (Outcome S A)) :
    run parts slots i ops h [.symbol id] k = some (.typeError,h) := by
  rw [ready ok,normalized];rfl

theorem missing (ok : slots i Service.number.name = true)
    (parts) (k : Amount → Heap S → Option (Outcome S A)) :
    run parts slots i ops h [] k = run parts slots i ops h [.undef] k := by
  rw [ready ok,ready ok];rfl

def Cached (s : State) (proto fn : ObjectId) :=
  let (id,h) := Bound.create .number proto s
  Bound.brand h id Service.number.name = true ∧
    ∀ legacy fallback, ∃ f t, Bound.getter .number fn legacy fallback (.object id) h =
      (Completion.normal (Value.object f),t) ∧ h.node f = none ∧ t.extra.captures f = some (Bound.Service.number,id) ∧
      ∀ mode next, Bound.getter .number fn mode next (.object id) t = (Completion.normal (Value.object f),t)

theorem cached (s : State) (proto fn) : Cached s proto fn :=
  have ok := (Bound.created .number proto s).2.2
  ⟨Bound.initialized ok,fun _ _ => Bound.repeated ok fn _ _⟩

structure Pattern where
  partition : Amount → Pieces
  fits : ∀ x, (partition x).length ≤ Arrays.maxLength
  room : ∀ x, (MathRange.render (partition x)).length ≤ 9007199254740991

def Pattern.singleNaN (data : Pattern) :=
  ∃ v, data.partition .nan = [(Options.ascii "nan",v)]

theorem nan_render {d : Pattern} (one : d.singleNaN) :
    d.partition .nan = [(Options.ascii "nan",MathRange.render (d.partition .nan))] := by
  obtain ⟨v,shape⟩ := one
  rw [shape]
  change _ = [(_,v ++ [])]
  rw [List.append_nil]

end JsProof.Objects.Intl.MathSingle
