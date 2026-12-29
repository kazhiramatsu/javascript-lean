import Test262TypedInPlaceSurfaceRead

/-!
All ordinary properties and conversion flags used by the Script are
observations on every mutable constructor path and both endian orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open TypedArrayIndex (Classified fetch)
open TypedArrayOrdinary (allowed allowed_iff)
open TypedCtorNew (Source Made)
open TypedColumn (ready built witness input normalize)

def verifyBody (f : Family) : Area → Body → Bool
  | .props,.props _ n v observed =>
      decide (n ≤ 64 ∧ observed = v) && (f.elements true).all (source n).valid
  | .primitive,.primitive xs ys called =>
      decide (called = false) &&
        (f.elements true).all fun e => TypedSort.valid true e (Override.exercise xs ys)
  | _,_ => false

def verify (area : Area) (p : Program) := verifyBody p.family area p.body

def All (f : Family) (test : Element → Factory → Bool → Prop) :=
  ∀ flags : Features, ∀ half le,
    Every (fun k => Visits (fun e => test e k le) (f.elements half))
      (TypedArraySetup.factories .mutable flags)

inductive Finished (f : Family) : Area → Body → Prop where
  | ordinary : (∀ prior : Symbols.Pool, Symbols.Earlier prior →
      Issued prior d ∧ All f (Returned n v (Symbols.next prior))) →
      Finished f .props (.props d n v v)
  | primitive : Override.Installed f → All f (Override.Sorted f xs ys) →
      Finished f .primitive (.primitive xs ys false)

def Passed (area : Area) (p : Program) := Finished p.family area p.body

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  unfold verify at ok
  unfold Passed
  cases body : p.body with
  | props d n v after =>
    rw [body] at ok
    cases area with
    | primitive => cases ok
    | props =>
      rw [verifyBody,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨small,rfl⟩,rows⟩ := ok
      refine .ordinary fun prior fresh => ⟨issued fresh _,?_⟩
      intro flags half le
      apply every
      intro k selected
      apply TypedArrayFamily.visits_iff.mpr
      intro e hit
      have full := (p.family.admitted e true).mpr
        ⟨((p.family.admitted e half).mp hit).1,.inl rfl⟩
      exact returned small ((checked_all _ _).mp rows e full) selected _ _ le
  | primitive xs ys called =>
    rw [body] at ok
    cases area with
    | props => cases ok
    | primitive =>
      rw [verifyBody,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,rows⟩ := ok
      refine .primitive (Override.installed _) ?_
      intro flags half le
      apply every
      intro k selected
      rw [roster] at selected
      apply TypedArrayFamily.visits_iff.mpr
      intro e hit
      have full := (p.family.admitted e true).mpr
        ⟨((p.family.admitted e half).mp hit).1,.inl rfl⟩
      exact Override.sorted (flags:=flags) ((checked_all _ _).mp rows e full) selected le

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInPlaceSurface
