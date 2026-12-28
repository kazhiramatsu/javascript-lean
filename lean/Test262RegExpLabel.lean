import ObjectRegExpNamedMethod
import ObjectRegExpReference

/-! A restricted capture grammar. Number all groups in source order,
reset the set of occupied names at top-level disjunctions only, and
keep both original flag orders. Without repetitions each branch can
participate at most once in a match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLabel
open Values (Text)
open Objects.RegExpCore (Pattern)
open Objects.RegExpNames (Names)

def start (c : Nat) := decide (65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ c = 36 ∨ c = 95)
def digit (c : Nat) := decide (48 ≤ c ∧ c ≤ 57)
def label : Text → Bool
  | [] => false
  | x :: xs => start x && xs.all (fun c => start c || digit c)

def single (u : Nat) : Option Pattern :=
  if u = 46 then some (.one ⟨[.atom (.dot false)],false⟩)
  else if digit u || (start u && u != 36) then
    some (.one ⟨[.atom (.literal u)],false⟩)
  else none

structure Branch where
  body : Pattern := .empty
  names : Names := []
  seen : List Text := []
  nonempty : Bool := false

def Branch.add (b : Branch) (p : Pattern) : Branch :=
  {b with body := if b.nonempty then .seq b.body p else p, nonempty := true}

def Branch.group (b : Branch) (name : Option Text) (p : Pattern) : Branch :=
  let updated := b.add (.group (b.names.length+1) p)
  {updated with
    names := b.names ++ [name]
    seen := match name with | some s => s :: b.seen | none => b.seen}

def permitted (b : Branch) (s : Text) := label s && !b.seen.any (fun v => decide (s = v))

theorem independent (ok : permitted b s = true) : label s = true ∧ s ∉ b.seen := by
  obtain ⟨valid,unused⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨valid,?_⟩
  generalize b.seen = xs at *
  induction xs with
  | nil => intro h;cases h
  | cons y xs ih =>
    intro h
    cases h with
    | head =>
      rw [List.any_cons,decide_eq_true rfl] at unused
      cases unused
    | tail _ rest =>
      apply ih _ rest
      rw [List.any_cons] at unused
      cases same : decide (s = y)
      · rw [same] at unused
        exact unused
      · rw [same] at unused
        cases unused

abbrev Arm := Pattern × Names

def join (first : Option Pattern) (b : Branch) :=
  match first with
  | none => b.body
  | some p => Pattern.alt p b.body

def branches : Nat → Option Pattern → Branch → Text → Option Arm
  | _,first,b,[] => if b.nonempty then some (join first b,b.names) else none
  | n+1,first,b,124 :: more =>
    if b.nonempty then branches n (some (join first b)) {names := b.names} more else none
  | n+1,first,b,40 :: 63 :: 60 :: cs => do
    let (s,c :: 41 :: more) ← Objects.RegExpReplace.closing cs | none
    guard (permitted b s)
    branches n first (b.group (some s) (← single c)) more
  | n+1,first,b,40 :: c :: 41 :: more => do
    branches n first (b.group none (← single c)) more
  | n+1,first,b,c :: cs => do
    branches n first (b.add (← single c)) cs
  | _,_,_,_ => none

def flags : Text → Bool
  | [] | [103] | [117] | [103,117] | [117,103] => true
  | _ => false

def compile (s f : Text) : Option Objects.RegExpNames.Program := do
  guard (flags f)
  let (body,ns) ← branches s.length none {} s
  return ⟨body,ns,f.contains 103,f.contains 117⟩

theorem faithful (ok : compile s f = some p) :
    flags f = true ∧ branches s.length none {} s = some (p.body,p.names) ∧
    p.code.captures = p.names.length ∧ p.code.global = f.contains 103 ∧
    p.unicode = f.contains 117 := by
  rw [compile,guard] at ok
  split at ok
  next yes =>
    obtain ⟨_,_,next⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨body,ns⟩,hit,last⟩ := Objects.Assign.bind_some_iff.mp next
    cases last
    exact ⟨yes,hit,rfl,rfl,rfl⟩
  next => cases ok

end JsProof.Test262.RegExpLabel

