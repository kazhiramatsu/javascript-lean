import Test262TypedImmutableSpeciesContrast

/-!
Both byte orders, both Float16 rosters and every selected input factory
are quantified. The result is always backed by a distinct immutable
buffer, independently of the input factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

def verify (p : Program) :=
  decide (p.input.length = 2 ∧ p.output.length = 2 ∧ p.events = (expected p.op).map Event.label)
    && p.input.all TypedImmutableGate.usable && p.output.all TypedImmutableGate.usable

def Ran (p : Program) (le : Bool) (f : Factory) (e : Element) : Prop :=
  ∃ xs ys a w s t, Converted e p.input xs ∧ Converted e p.output ys ∧
    Source e le xs f a ∧ readableView a f ∧ Prepared e le ys w ∧
    Failed p.op a e w ys.length s t ∧ t.events.map Event.label = p.events ∧
    Produced (ops w e ys.length) (fun _ => w.locked) .read (receiver a) (.size (requesting p.op))
      (point s) (.normal (full e ys.length 1),point t)

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → ∀ f ∈ flags.factories,
    ∀ le enabled, Visits (Ran p le f) (Family.all.elements enabled)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨n,m,events⟩,xs⟩,ys⟩ := ok
  intro flags _ f visit le enabled
  apply TypedArrayFamily.visits_iff.mpr
  intro e _
  have sn : (column e p.input).length = 2 := by rw [column,List.length_map,n]
  have sm : (column e p.output).length = 2 := by rw [column,List.length_map,m]
  have cap : 2 ≤ 10 := by decide
  obtain ⟨a,source⟩ := input (TypedImmutableGate.encodes xs e)
    (Nat.le_trans (Nat.le_of_eq sn) cap) le visit
  have bound := Nat.le_trans (Nat.le_of_eq sm) cap
  obtain ⟨_,made⟩ := TypedImmutableGate.build (TypedImmutableGate.encodes ys e) bound le 0
  obtain ⟨w,prepared⟩ := TypedImmutableGate.prepare made bound
  obtain ⟨s,t,run,trace⟩ := failure source sn prepared p.op
  have actual := returned prepared s (requesting p.op) a
  have fixed := congrArg (fun p => p.2.extra) (TypedArrays.Immutable.Create.unique run.result actual)
  refine ⟨_,_,_,_,_,_,TypedImmutableGate.converted xs e,TypedImmutableGate.converted ys e,
    source,validated f (source.size.trans (congrArg some sn)),prepared,run,?_,?_⟩
  · rw [trace,events]
  · change t = finished (lookup s) (requesting p.op) at fixed
    rw [fixed]
    exact readPass source.kind sm prepared p.op s

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedImmutableSpecies
