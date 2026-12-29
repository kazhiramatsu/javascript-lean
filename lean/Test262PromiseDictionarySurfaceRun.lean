import Test262PromiseDictionarySurfaceRealm

/-!
Each successful descriptor check entails an ordinary write and a read-back, restoration for writable data and deletion leaving every different key unchanged. The value expression in the standard try declaration is an evaluated method reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionarySurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (World functionProto functionCtor)
open PromiseSurface (ctor Spec Verified data data_effect)

def probe (h : World) (i : Nat) (k : Key) (s : Spec) : Bool :=
  (data h.heap i k s).isSome

def Probed (h : World) (i : Nat) (k : Key) (s : Spec) : Prop :=
  ∃ t, data h.heap i k s = some t ∧ Verified h.heap t i k s

theorem probed {h i k s} (ok : probe h i k s = true) : Probed h i k s := by
  unfold probe at ok
  cases hit : data h.heap i k s with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨t,hit,data_effect hit⟩

def check (p : Program) : Bool :=
  let w := realm p
  match p with
  | .attempt s =>
    decide (PromiseSurface.get w ctor (key "try") = some (.object methodId)) &&
      probe w ctor (key "try") s
  | .keyed v (.owner s) => probe w ctor (key v.label) s
  | .keyed _ (.metadata length s) =>
    probe w methodId (key (if length then "length" else "name")) s
  | .keyed _ .extensible => (w.heap.node methodId).any Object.extensible
  | .keyed _ .parent => decide (w.parent methodId = w.data functionCtor (key "prototype"))
  | .keyed _ (.construct expected) => !expected

def Observed (p : Program) : Prop :=
  let w := realm p
  match p with
  | .attempt s =>
    PromiseSurface.get w ctor (key "try") = some (.object methodId) ∧
      Probed w ctor (key "try") s
  | .keyed v (.owner s) => Probed w ctor (key v.label) s
  | .keyed _ (.metadata length s) =>
    Probed w methodId (key (if length then "length" else "name")) s
  | .keyed _ .extensible =>
    (method p).extensible = true ∧ Harness.Returns none (.flag true) .undef
  | .keyed _ .parent =>
    w.parent methodId = some (.object functionProto) ∧
    w.data functionCtor (key "prototype") = some (.object functionProto)
  | .keyed v (.construct expected) => expected = false ∧ New.Denied v

theorem observed {p : Program} (ok : check p = true) : Observed p := by
  cases p with
  | attempt s =>
    rw [check] at ok
    exact ⟨rfl,probed ok⟩
  | keyed v q =>
    cases q with
    | owner | metadata => exact probed ok
    | extensible => exact ⟨rfl,.assertTrue⟩
    | parent => exact ⟨rfl,rfl⟩
    | construct expected =>
      cases expected
      · exact ⟨rfl,New.denied v⟩
      · cases ok

def verify (k : Kind) (p : Program) := decide (p.kind = k) && check p
def Passed (k : Kind) (p : Program) := p.kind = k ∧ Ready p ∧ Observed p

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  obtain ⟨h,v⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨of_decide_eq_true h,ready p,observed v⟩
end JsProof.Test262.PromiseDictionarySurface
