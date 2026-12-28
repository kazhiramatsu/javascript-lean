import ObjectRegExpTrackExec
import Test262RegExpNameAtoms

/-! Parse complete, case-sensitive UTF-16 literals with exact repeats.
Resolve references against all group names after parsing, including
later arms. Reject conflicting labels and unsupported flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTrack
open Objects
open Values (Text)
open RegExpTracks (Term)
open RegExpNameGrammar (key)

def group : Text → Option (Option (Option Text) × Text)
  | 63 :: 58 :: tail => some (none,tail)
  | 63 :: 60 :: input => do
    let (name,tail) ← key input
    return (some (some name),tail)
  | 63 :: _ => none
  | xs => some (some none,xs)

def atom : Text → Option (Term × Text)
  | [] => none
  | 92 :: 107 :: 60 :: input => do
    let (name,tail) ← key input
    return (.back name,tail)
  | c :: tail => do
    guard (65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57 ∨ c = 95)
    return (.literal c,tail)

def quantify (p : Term) : Text → Term × Text
  | 123 :: c :: 125 :: rest =>
    if 48 ≤ c ∧ c ≤ 57 then (.times (c-48) p,rest)
    else (p,123 :: c :: 125 :: rest)
  | rest => (p,rest)

def wrap (p : Term) : Option (Option Text) → Term
  | none => p
  | some k => .capture k p

def append : Term → Term → Term
  | .empty,q => q
  | p,q => .seq p q

def expression : Nat → Term → Text → Option (Term × Text)
  | _,p,[] => some (p,[])
  | _,p,41 :: tail => some (p,41 :: tail)
  | n+1,p,124 :: tail => do
    let (q,rest) ← expression n .empty tail
    return (.alt p q,rest)
  | n+1,p,40 :: tail => do
    let (k,xs) ← group tail
    let (q,41 :: rest) ← expression n .empty xs | none
    let (piece,more) := quantify (wrap q k) rest
    expression n (append p piece) more
  | n+1,p,c :: tail => do
    let (q,rest) ← atom (c :: tail)
    let (piece,more) := quantify q rest
    expression n (append p piece) more
  | _,_,_ => none

def flags (d : Bool) : Text := if d then [100] else []

def pattern (d : Bool) (s f : Text) : Option Term := do
  if f = flags d then
    let (p,[]) ← expression s.length .empty s | none
    if p.names.length ≤ 128 && RegExpNames.hasNames p.names && p.checked p.names then
      return p
  none

def header (d : Bool) (s f : Text) := (pattern d s f).map Term.layout

structure Parsed (d : Bool) (s f : Text) (p : Term) : Prop where
  mode : f = flags d
  grammar : expression s.length .empty s = some (p,[])
  bounded : p.names.length ≤ 128
  named : RegExpNames.hasNames p.names = true
  legal : p.Legal p.names
  layout : header d s f = some p.layout

theorem parsed (ok : pattern d s f = some p) : Parsed d s f p := by
  have layout : header d s f = some p.layout := by rw [header,ok];rfl
  unfold pattern at ok
  split at ok
  next mode =>
    obtain ⟨⟨body,rest⟩,grammar,done⟩ := Assign.bind_some_iff.mp ok
    cases rest with
    | cons => cases done
    | nil =>
      dsimp only at done
      split at done
      next yes =>
        cases done
        obtain ⟨initial,valid⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨small,named⟩ := Bool.and_eq_true_iff.mp initial
        exact ⟨mode,grammar,of_decide_eq_true small,named,
          (RegExpTracks.separated _).mp valid,layout⟩
      next => cases done
  next => cases ok

end JsProof.Test262.RegExpTrack
