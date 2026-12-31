import ObjectIntlHourCycleFields

/-!
Default short and long cycles need only belong to their
corresponding families. ECMA-402 §11.2.3 leaves those values to
the implementation. The extra assumption for Japanese is explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.HourCycle
open Values (Text)
open Options (ascii field)

def names := ["en","fr","it","ja","zh","ko","ar","hi"].map ascii
def ja := ascii "ja"

def target (language : Text) : Code := if language = ja then .h11 else .h12

structure Accepted (x : Text) (d : Data) : Prop where
  normal : cycle d {} ∈ codes
  short : cycle d {hour12:=some true} ∈ shortCodes
  long : cycle d {hour12:=some false} ∈ longCodes
  same : (if (cycle d {}).short then cycle d {hour12:=some true}
    else cycle d {hour12:=some false}) = cycle d {}
  match24 : cycle d {hour12:=some false} = .h23

theorem family (d : Data) :
    d.twelve ∈ shortCodes ∧ d.twentyFour ∈ longCodes := by
  have a := d.early
  have b := d.late
  constructor
  · cases h : d.twelve <;> rw [h] at a <;> cases a <;> decide
  · cases h : d.twentyFour <;> rw [h] at b <;> cases b <;> decide

def Agrees (d : Data) :=
  d.regular = (if d.regular.short then d.twelve else d.twentyFour) ∧
    d.twentyFour = .h23

theorem acceptedFive (x : Text) {d : Data} (host : Agrees d) : Accepted x d :=
  ⟨(accepted d.regular).2.1,(family d).1,(family d).2,host.1.symm,host.2⟩

def Matches (x : Text) (d : Data) := Accepted x d ∧
  cycle d {hour12:=some true} = target x

theorem exactCondition (x : Text) (d : Data) :
    Matches x d ↔ Agrees d ∧ d.twelve = target x :=
  ⟨fun h => ⟨⟨h.1.same.symm,h.1.match24⟩,h.2⟩,fun h => ⟨acceptedFive x h.1,h.2⟩⟩

def normallyShort (x : Text) :=
  (["en","ko","ar","hi"].map ascii).any (fun y => decide (y = x))

def sample (x : Text) : Data :=
  ⟨if normallyShort x then .h12 else .h23,.h12,.h23,rfl,rfl⟩

def alternate (x : Text) : Data :=
  if x = ja then ⟨.h23,.h11,.h23,rfl,rfl⟩ else sample x

theorem sampleAgrees (x : Text) : Agrees (sample x) := by
  unfold Agrees sample
  cases normallyShort x <;> exact ⟨rfl,rfl⟩

theorem other (x : Text) : Matches x (alternate x) := by
  apply (exactCondition x _).mpr
  unfold alternate target
  split
  · exact ⟨⟨rfl,rfl⟩,rfl⟩
  · exact ⟨sampleAgrees x,rfl⟩

inductive Rejected (f : Text → Data) : List Text → Nat → Prop
  | last : Accepted ja (f ja) → cycle (f ja) {hour12:=some true} = .h12 →
      target ja = .h11 → Code.h12 ≠ Code.h11 → Rejected f (ja::rest) 5
  | next : Matches x (f x) → Rejected f rest n → Rejected f (x::rest) (6+n)

theorem firstFailure : Rejected sample names 23 :=
  .next ⟨acceptedFive _ (sampleAgrees _),rfl⟩
    (.next ⟨acceptedFive _ (sampleAgrees _),rfl⟩
      (.next ⟨acceptedFive _ (sampleAgrees _),rfl⟩
        (.last (acceptedFive _ (sampleAgrees _)) rfl rfl (by decide))))

end JsProof.Objects.Intl.HourCycle
