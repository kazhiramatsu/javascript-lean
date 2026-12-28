import Test262TypedSpeciesStart
import ObjectArrayCreate

/-!
An ordinary Array or an implicitly returned ordinary receiver lacks
typed slots. A zero-length typed constructor result is instead a valid
view. Only a positive one-number requirement rejects it. Distinguish
an abrupt getter, a nonconstructor, and post-construction rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)

def returned (h : Memory) (kind : Product) : Outcome State V :=
  (.normal (.object resultId),{h with extra:={h.extra with made:=kind}})

def constructValues (id : Nat) (args : List V) (h : Memory) : Option (Outcome State V) := do
  if id = 6 then
    let o ← Arrays.construct none args
    return returned (h.setNode resultId o) .ordinary
  if id = 7 then return returned (h.setNode resultId {}) .ordinary
  if id = 8 then return returned h .empty
  if id = customId then return returned h .resized
  none

def construct (id : Nat) (args : Arguments) (h : Memory) := constructValues id args.values h

def slots (k : Element) (h : Memory) (id : Nat) : Option TypedArrays.View :=
  if id = resultId then
    match h.extra.made with
    | .empty => some ⟨k,outputBuffer,0,some 0⟩
    | .resized => some ⟨k,outputBuffer,0,none⟩
    | _ => none
  else none

def ops (k : Element) : TypedArrays.Species.Ops State :=
  ⟨selection,construct,slots k,fun _ _ => .live 0⟩

/-- A host can expose a different argument list to a custom species.
Keep the exact observed values separate from the specification's request. -/
def withArguments (k : Element) (req : Arguments) (ctor : Nat) (actual : List V) (h : Memory) :=
  Objects.Outcome.after (constructValues ctor actual h)
    (fun value t => some (TypedArrays.Species.finish (ops k) k req value t,t))

/-- Constructor 7 has no parameters and an empty body. Its ordinary
result lacks typed-array slots regardless of any extra argument. This
does not apply to a constructor that reads arguments or returns a view. -/
theorem empty_ignores (k : Element) (req : Arguments) (actual : List V) (h : Memory) :
    withArguments k req 7 actual h =
      TypedArrays.Species.create (ops k) k req 7 h ∧
    withArguments k req 7 actual h =
      some (.typeError,(returned (h.setNode resultId {}) .ordinary).2) :=
  ⟨rfl,rfl⟩

theorem auto_subarray (k : Element) (buffer offset : Nat) (h : Memory) :
    let req := Arguments.region buffer offset none
    req.values.length = 2 ∧ (req.values ++ [Objects.Value.undef]).length = 3 ∧
    withArguments k req 7 (req.values ++ [Objects.Value.undef]) h =
      TypedArrays.Species.create (ops k) k req 7 h :=
  ⟨rfl,rfl,(empty_ignores k _ _ h).1⟩

def insufficient (args : Arguments) (h : Memory) : Bool :=
  match h.extra.made with
  | .none => false
  | .ordinary => true
  | .empty | .resized => decide (0 < args.minimum)

def projected (k : Element) (fixed : Option Nat) : TypedArrays.Witness :=
  ⟨resultId,⟨k,outputBuffer,0,fixed⟩,.live 0⟩

theorem short_result (k : Element) (fixed : Option Nat) (args : Arguments)
    (need : 0 < args.minimum)
    (size : (projected k fixed).length = some 0) :
    TypedArrays.Species.check k args (projected k fixed) = .typeError := by
  rw [TypedArrays.Species.check,size]
  dsimp only
  rw [ite_eq_left need]

theorem denied {args : Arguments} {h : Memory} (insuff : insufficient args h = true)
    (k : Element) :
    TypedArrays.Species.finish (ops k) k args (.object resultId) h = .typeError := by
  rw [TypedArrays.Species.finish]
  change (match TypedArrays.validate (slots k h) (fun _ => .live 0) (.object resultId) with
    | .normal w => TypedArrays.Species.check k args w
    | .typeError => .typeError
    | .throwValue e => .throwValue e) = _
  rw [insufficient] at insuff
  cases product : h.extra.made with
  | none => rw [product] at insuff;cases insuff
  | ordinary =>
    have miss : slots k h resultId = none := by rw [slots,ite_eq_left rfl,product]
    rw [TypedArrays.validate,TypedArrays.read,miss]
    rfl
  | empty =>
    rw [product] at insuff
    have found : slots k h resultId = some ⟨k,outputBuffer,0,some 0⟩ :=
      by rw [slots,ite_eq_left rfl,product]
    have fit : (projected k (some 0)).view.Fits 0 :=
      (TypedArrays.fixed_iff (count:=0) rfl).mpr (by
        change 0 + 0 * k.bytes ≤ 0
        rw [Nat.zero_mul]
        exact Nat.le_refl _)
    have valid : TypedArrays.validate (slots k h) (fun _ => .live 0) (.object resultId) =
        .normal (projected k (some 0)) :=
      TypedArrays.accepted_iff.mpr ⟨_,_,0,rfl,found,rfl,fit,rfl⟩
    rw [valid]
    exact short_result k (some 0) args (of_decide_eq_true insuff) (TypedArrays.live_length fit)
  | resized =>
    rw [product] at insuff
    have found : slots k h resultId = some ⟨k,outputBuffer,0,none⟩ :=
      by rw [slots,ite_eq_left rfl,product]
    have fit : (projected k none).view.Fits 0 :=
      (TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)
    have valid : TypedArrays.validate (slots k h) (fun _ => .live 0) (.object resultId) =
        .normal (projected k none) :=
      TypedArrays.accepted_iff.mpr ⟨_,_,0,rfl,found,rfl,fit,rfl⟩
    rw [valid]
    refine short_result k none args (of_decide_eq_true insuff) ?_
    have len := TypedArrays.live_length (i:=resultId) fit
    exact len.trans (congrArg some (Nat.zero_div _))

inductive Failure where
  | typeError | testError
  deriving Repr, Lean.ToExpr, DecidableEq

def Failure.completion : Failure → Objects.Completion TypedArrays.Witness
  | .typeError => .typeError
  | .testError => .throwValue error

def reject (args : Arguments) (h : Memory) : Option (Failure × Memory) := do
  let (answer,t) ← SpeciesConstructor.run selection h 0
  match answer with
  | .throwValue e =>
    guard (decide (e = error))
    return (.testError,t)
  | .typeError => return (.typeError,t)
  | .normal id =>
    let (.normal v,u) ← construct id args t | none
    guard (decide (v = .object resultId))
    guard (insufficient args u)
    return (.typeError,u)

theorem rejected {h t : Memory} {args : Arguments} {bad : Failure}
    (w : TypedArrays.Witness) (first : w.id = 0)
    (ok : reject args h = some (bad,t)) :
    Produced (ops w.view.element) w args h (bad.completion,t) := by
  obtain ⟨⟨choice,u⟩,chosen,tail⟩ := unpack ok
  rw [← first] at chosen
  have select := SpeciesConstructor.run_iff.mp chosen
  cases choice with
  | typeError => cases tail;exact .typeError select
  | throwValue e =>
    obtain ⟨_,same,done⟩ := unpack tail
    have eq := of_decide_eq_true (guarded same)
    cases eq;cases done
    exact .thrown select
  | normal id =>
    obtain ⟨⟨answer,m⟩,made,rest⟩ := unpack tail
    cases answer with
    | normal v =>
      obtain ⟨_,what,rest⟩ := unpack rest
      obtain ⟨_,why,done⟩ := unpack rest
      have eq := of_decide_eq_true (guarded what)
      cases eq;cases done
      exact .normal select (.normal made (Prod.ext (denied (guarded why) _) rfl))
    | _ => cases rest
end JsProof.Test262.TypedSpecies
