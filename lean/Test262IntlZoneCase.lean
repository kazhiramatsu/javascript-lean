import Test262IntlZoneCaseRead
import Test262Source
import Test262Reflexivity

/-!
A version-specific diagnosis. Under identifier-preserving resolution
every created candidate succeeds. Under the observed primary mapping
even an arbitrary supportedValuesOf tail cannot move the first failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlZoneCase
open Values (Text Number)
open Objects


open Intl.ZoneCase
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

theorem take_prefix {front rest} (ok : starts front rest = true) :
    ∃ tail, rest = front ++ tail := by
  induction front generalizing rest with
  | nil => exact ⟨rest,rfl⟩
  | cons x xs ih =>
    cases rest with
    | nil => cases ok
    | cons y ys =>
      rw [starts,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨tail,rfl⟩ := ih ok.2
      rw [ok.1]
      exact ⟨tail,rfl⟩

structure Passed (p : Source) : Prop where
  left : accepts front p.opening = true
  literals : Written p.rows.body p.rows.labels
  finalLiteral : nameOK p.last = true
  right : accepts back p.ending = true
  count : p.labels.length = 595
  preserved : ∀ {xs} {cat : Zones xs}, Conditions cat p.labels → Exercised cat p.labels
  replaced : ∀ {xs} {cat : Zones xs}, Older cat → Until cat (merged p.labels xs) 66

theorem verified {p : Source} (ok : verify p = true) : Passed p := by
  rw [verify,checkFields,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨front,last⟩,back⟩,count⟩,beginning⟩ := ok
  refine ⟨front,p.rows.tree,last,back,count,?_,fun old => failure old (take_prefix beginning)⟩
  intro xs cat data
  apply all data
  intro id mem
  rcases List.mem_append.mp mem with given|final
  · exact suitableWritten p.rows.tree id given
  · have eq := List.mem_singleton.mp final
    rw [eq]
    exact (Bool.and_eq_true _ _).mp last |>.2

def Diagnosis (strict : Bool) (effective : String) : Prop :=
  ∃ header p, effective = script strict (header ++ Source.body p) ∧
    headerOK header = true ∧ Passed p

theorem both {p : Source} {header : String}
    (comment : headerOK header = true) (ok : verify p = true) (mode : Bool) :
    Diagnosis mode (script mode (header ++ p.body)) :=
  ⟨header,p,rfl,comment,verified ok⟩

/-- Candidate discovery. Proof generation separately checks the rendering,
not a success bit calculated by the discovery pass. -/
structure Suggestion where
  opening : String
  cells : List Cell
  last : String
  ending : String

def idOf? (s : String) : Option String := do
  let ' '::' '::'"'::rest := s.toList | none
  let '"'::cs := rest.reverse | none
  return String.ofList cs.reverse

def cellOf (s : String) : Cell :=
  match s.toList.reverse with
  | ','::cs => match idOf? (String.ofList cs.reverse) with
    | some id => .name id
    | _ => .trivia s
  | _ => .trivia s

def splitRows (body : String) : Option Suggestion := do
  let init := "const timeZoneIdentifiers = ["
  let [before,after] := body.splitOn (init ++ "\n") | none
  let [middle,closing] := after.splitOn "\n];" | none
  let final::cs := (middle.splitOn "\n").reverse | none
  let last ← idOf? final
  return ⟨before ++ init,cs.reverse.map cellOf,last,"];" ++ closing⟩

def discover (body : String) : Bool := Id.run do
  let some s := splitRows body | return false
  return s.cells.all Cell.safe &&
    checkFields s.opening s.last s.ending (keys s.cells ++ [ascii s.last])

end JsProof.Test262.IntlZoneCase
