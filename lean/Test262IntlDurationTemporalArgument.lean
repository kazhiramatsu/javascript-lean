import Test262IntlDurationTemporalSlots
import Test262IntlDurationTemporalSyntax
import ObjectIntlDurationISOLabel
import Test262IntlDurationPatternRun

/-!
Apply the caller’s constructor to exact integral arguments or parse the supplied UTF-16 duration. Keep ordinary duration-like access ordered and validate the result independently of both Temporal branches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Objects.Temporal (World)
open Intl.Duration (Record)

open IntlDurationPattern (valid direct Invoked invoked)
open TemporalDurationString (Converted Make Stored make_duration)
open TemporalDurationOperand (Copy copied)
open TemporalInvalid (Realm)

def constructor (args : List Nat) : TemporalConstruct.Input :=
  ⟨.duration,args.map (fun n : Nat => .integer (Int.ofNat n))⟩

def Operand.text : Operand → Bool
  | .object _ => false
  | .string _ => true

def Operand.compute : Operand → Option Record
  | .object args => TemporalDurationOperand.value (constructor args)
  | .string value => Temporal.DurationLiteral.parse value

def Operand.interpolates (x : Operand) (parts : Bool) (d : Record) :=
  parts || x.text || Intl.Duration.Render.Label.checked d

def matchesInput (parts text : Bool) (row : Row) : Bool :=
  decide (row.operand.text = text) && valid row.fields &&
    match row.operand.compute with
    | none => false
    | some d => d.valid && row.operand.interpolates parts d && decide (d = direct row.fields)

variable {args : List Nat} {d : Record} {x : Operand} {parts text : Bool}

def Established (args : List Nat) (d : Record) :=
  (constructor args).Valid (.duration d) ∧
  ∀ (r : Realm) (w : World Unit), ∃ i u j t, Make r w (.duration d) i u ∧ Copy r u d i j t

theorem built (ok : (Operand.object args).compute = some d) :
    Established args d := by
  have read := (TemporalDurationOperand.duration ok).2
  refine ⟨read,fun r w => ?_⟩
  obtain ⟨i,u,made,stored,_⟩ := make_duration r w (d:=d) read.2.2.2
  obtain ⟨j,t,spent⟩ := copied stored
  exact ⟨i,u,j,t,made,spent⟩

inductive Obtained (parts : Bool) : Operand → Record → Prop where
  | object {args : List Nat} {d : Record} : Established args d → (parts = false → Intl.Duration.Render.Label.Printed d) →
      Obtained parts (.object args) d
  | string {s : Text} {d : Record} : Temporal.DurationLiteral.Parsed s d →
      (∀ (r : Realm) (w : World Unit), ∃ i t, Converted r (.primitive (.text s)) d w i t ∧
        Stored r t i (.duration d) ∧ w.extendsHeap t) →
      (∀ next, Intl.Duration.resolve next (.scalar (.primitive (.text s))) = some .rangeError) →
      Obtained parts (.string s) d

theorem obtained (ok : x.compute = some d) (good : d.valid = true)
    (label : x.interpolates parts d = true) : Obtained parts x d := by
  cases x with
  | object args =>
    refine .object (built ok) ?_
    intro no
    rw [no] at label
    exact Intl.Duration.Render.Label.prints label
  | string s =>
    have read := Temporal.DurationLiteral.parsed (xs:=s) ok
    refine .string read ?_ (previousEdition s ⟨[],()⟩).2
    intro r w
    obtain ⟨i,t,made,stored,extends_⟩ := make_duration r w good
    exact ⟨i,t,.string rfl read made,stored,extends_⟩

structure Equivalent (parts text : Bool) (row : Row) (d : Record) : Prop where
  kind : row.operand.text = text
  bag : Invoked false row.fields
  input : row.operand.compute = some d
  good : d.valid = true
  operand : Obtained parts row.operand d
  equal : d = direct row.fields
  ordinary : ∀ (r : Realm) (w : World Unit), ∃ i t,
    Make r w (.duration (direct row.fields)) i t ∧ Stored r t i (.duration (direct row.fields))

theorem equivalent {row} (ok : matchesInput parts text row = true) :
    ∃ d, Equivalent parts text row d := by
  rw [matchesInput,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨kind,bag⟩,rest⟩ := ok
  cases eq : row.operand.compute with
  | none => rw [eq] at rest;cases rest
  | some d =>
    rw [eq] at rest
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at rest
    refine ⟨d,of_decide_eq_true kind,invoked bag false,eq,rest.1.1,
      obtained eq rest.1.1 rest.1.2,rest.2,?_⟩
    intro r w
    rw [← rest.2]
    obtain ⟨i,t,made,stored,_⟩ := make_duration r w rest.1.1
    exact ⟨i,t,made,stored⟩

end JsProof.Test262.IntlDurationTemporal
