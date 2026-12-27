import ObjectStringReplacePath
import ObjectStringMatchAllNull
import Test262StringEditionReadV

/-! Ordinary primitive lookup for the ES2025 protocol gate. A primitive
String is boxed, yet Get still uses the original primitive receiver.
An active replacement function is distinct from built-in conversion
methods and from all own methods of newly returned objects. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallback
open Objects
open Values (Text)
open StringScripts (World State)
open Strings.Replacement (Request Mode)

def primitiveGet (h : World) (v : Objects.Value) (k : Key) : Option (Outcome State Objects.Value) := do
  let box ← Boxing.run StringEdition.boxing h .valueOf v
  let .normal i := box.result | none
  get StringScripts.getter box.heap i k v 3

theorem primitive_read (hit : primitiveGet h v k = some out) :
    ∃ box i, Boxing.Executes StringEdition.boxing h .valueOf v box ∧ box.result = .normal i ∧
    Get StringScripts.getter box.heap i k v 3 out := by
  obtain ⟨box,made,rest⟩ := Assign.bind_some_iff.mp hit
  split at rest
  next i norm => exact ⟨box,i,Boxing.run_iff.mp made,norm,get_iff.mpr rest⟩
  next => cases rest

abbrev Callback := World → List Objects.Value → Option (Outcome State Objects.Value)

def ops (fn : ObjectId) (body : Callback) : Strings.Protocol.Ops State :=
  let base := StringScripts.operations
  let lib := {base with
    conversion.callable := fun h v => decide (v = .object fn) || base.conversion.callable h v
    conversion.call := fun h f recv args =>
      if f = .object fn then
        if recv = .undef then body h args else none
      else base.conversion.call h f recv args}
  ⟨lib,StringEdition.symbol,primitiveGet⟩

theorem callable (fn : ObjectId) (body : Callback) (h : World) :
    (ops fn body).strings.conversion.callable h (.object fn) = true :=
  (Bool.or_eq_true ..).mpr (.inl (decide_eq_true rfl))

theorem invoke (fn : ObjectId) (body : Callback) (h : World) (vs : List Objects.Value) :
    (ops fn body).strings.conversion.call h (.object fn) .undef vs = body h vs := by
  dsimp only [ops]
  rw [ite_eq_left rfl,ite_eq_left rfl]

def request (fn : ObjectId) (m : Mode) (s q : Text) : Request :=
  ⟨m,.primitive (.text s),.primitive (.text q),.object fn⟩

def run (fn : ObjectId) (body : Callback) (m : Mode) (s q : Text) (h : World) :=
  if Strings.allowed s && StringEdition.supported (.text q) then
    Strings.Replacement.dispatch .es2025 (ops fn body) (request fn m s q) h
  else none

structure Evaluated (fn : ObjectId) (body : Callback) (m : Mode) (s q : Text)
    (h : World) (out : Strings.Functional.Trace State) : Prop where
  listed : StringReplace.Listed m
  dispatch : Strings.Replacement.Dispatched .es2025 (ops fn body) (request fn m s q) h out
  normalInput : Text.Representable s ∧ Boxing.Boxable (.primitive (.text q))
  stages : ∃ t, Strings.Protocol.Executed .es2025 (ops fn body) (request fn m s q).input h
    (.normal none,t) ∧
    Strings.Functional.Executed (ops fn body).strings m ⟨.object fn,s,q⟩ t out

theorem evaluated (ok : run fn body m s q h = some out) : Evaluated fn body m s q h out := by
  rw [run] at ok
  split at ok
  next valid =>
    have proof := Strings.Replacement.dispatch_iff.mp ok
    obtain ⟨t,absent,rest⟩ := proof
    obtain ⟨subject,query⟩ := (Bool.and_eq_true ..).mp valid
    refine ⟨StringReplace.listed _,⟨t,absent,rest⟩,
      ⟨Strings.allowed_iff.mp subject,StringEdition.boxable query⟩,t,absent,?_⟩
    have good : Strings.allowed q = true := by
      change (decide (q.length ≤ 4294967295) && q.all _) = true at query
      obtain ⟨bound,units⟩ := (Bool.and_eq_true ..).mp query
      exact (Bool.and_eq_true ..).mpr ⟨units,decide_eq_true
        (Nat.le_trans (of_decide_eq_true bound) (by decide))⟩
    have start := Strings.Replacement.fallback_iff.mpr rest
    rw [Strings.Replacement.fallback,request,Strings.Replacement.convert,
      Strings.MatchCreation.primitive subject] at start
    dsimp only [Bind.bind,Option.bind] at start
    rw [Strings.Replacement.convert,Strings.MatchCreation.primitive good] at start
    dsimp only [Bind.bind,Option.bind] at start
    rw [Strings.Replacement.select,callable] at start
    exact Strings.Functional.run_iff.mp start
  next => cases ok

end JsProof.Test262.StringCallback
