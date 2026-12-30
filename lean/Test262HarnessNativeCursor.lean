import Test262HarnessSelfAtom
import Test262AsyncRenderingMatcher
import ObjectAssignPlan

/-!
The independent ASCII cursor of harness/nativeFunctionMatcher.js. Each non-trivia step consumes at least one unit. The depth relation uses no fuel parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessNative
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Trivia where
  | plain | line | openBlock | block (star : Bool)
  deriving DecidableEq

def newline (u : Nat) : Bool := u == 10 || u == 13

def spacing (u : Nat) : Bool := (9 ≤ u && u ≤ 13) || u == 32

/-- Mimic the pinned matcher, which calls indexOf('*/', pos) at the slash. In
this *helper* the opening star may also close a three-unit slash-star-slash. -/
def proceed (m : Trivia) (u : Nat) (tail : Text) : Option Trivia :=
  match m with
  | .line => some (if newline u then .plain else .line)
  | .openBlock => some (.block true)
  | .block star => some (if star && u == 47 then .plain else .block (u == 42))
  | .plain =>
    if spacing u then some .plain else
    if u == 47 && tail.head? == some 47 then some .line else
    if u == 47 && tail.head? == some 42 then some .openBlock else none

def trivia : Trivia → Text → Option Text
  | .plain,[] | .line,[] => some []
  | .openBlock,[] | .block _,[] => none
  | m,u::s =>
    match proceed m u s with
    | some next => trivia next s
    | none => some (u::s)

theorem trivia_le (ok : trivia mode xs = some ys) : ys.length ≤ xs.length := by
  induction xs generalizing mode with
  | nil => cases mode <;> cases ok <;> exact Nat.le_refl _
  | cons x xs ih =>
    rw [trivia] at ok
    split at ok
    · exact Nat.le.step (ih ok)
    · cases ok; exact Nat.le_refl _

/-- The helper tests only the previous unit for a backslash. It does not
count a run of escapes or treat a template as a quoted string. -/
def quoted (q : Nat) : Bool → Text → Option Text
  | _,[] => none
  | slash,u::s =>
    if u == q && !slash then some s else
    if newline u then none else quoted q (u == 92) s

theorem quote_lt (ok : quoted q slash xs = some ys) : ys.length < xs.length := by
  induction xs generalizing slash with
  | nil => cases ok
  | cons x xs ih =>
    rw [quoted] at ok
    split at ok
    · cases ok;exact Nat.lt_succ_self _
    · split at ok
      · cases ok
      · exact Nat.lt_succ_of_lt (ih ok)

def cursor (s : Text) : Option (Nat × Text) := do
  let u::t ← trivia .plain s | none
  if u == 34 || u == 39 then return (u, ← quoted u false t)
  pure (u,t)

theorem cursor_lt (ok : cursor xs = some (u,ys)) : ys.length < xs.length := by
  rw [cursor] at ok
  obtain ⟨left,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases left with
  | nil => cases rest
  | cons a t =>
    have le := trivia_le read
    change (if a == 34 || a == 39 then
        (do pure (a,← quoted a false t)) else pure (a,t)) = some (u,ys) at rest
    split at rest
    · obtain ⟨tail,quote,answer⟩ := Assign.bind_some_iff.mp rest
      cases answer
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (quote_lt quote)) le
    · cases rest
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) le

def advance (op cl depth u : Nat) : Option Nat :=
  if u == op then some (depth+1) else
  if u == cl then
    match depth with
    | 0 => none
    | n+1 => some n
  else some depth

def walk (op cl : Nat) : Nat → Nat → Text → Option Text
  | 0,_,_ => none
  | fuel+1,depth,s => do
    let (u,t) ← cursor s
    match advance op cl depth u with
    | none => some t
    | some d => walk op cl fuel d t

inductive Match (op cl : Nat) : Nat → Text → Text → Prop where
  | endAt (read : cursor s = some (u,t)) (close : advance op cl depth u = none) :
      Match op cl depth s t
  | step (read : cursor s = some (u,t)) (more : advance op cl depth u = some d)
      (next : Match op cl d t rest) : Match op cl depth s rest

theorem walked (ok : walk op cl fuel depth s = some t) : Match op cl depth s t := by
  induction fuel generalizing depth s with
  | zero => cases ok
  | succ n ih =>
    rw [walk] at ok
    obtain ⟨⟨u,tail⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases eq : advance op cl depth u with
    | none =>
      have done : some tail = some t := by rw [←rest];simp only [eq]
      cases done;exact .endAt read eq
    | some d =>
      have sub : walk op cl n d tail = some t := by rw [←rest];simp only [eq]
      exact .step read eq (ih sub)

theorem Match.replay (run : Match op cl depth s t) (enough : s.length ≤ fuel) :
    walk op cl fuel depth s = some t := by
  induction run generalizing fuel with
  | endAt read closed =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _
        (Nat.lt_of_lt_of_le (cursor_lt read) enough))
    | succ =>
      rw [walk,read];simp only [Option.bind_eq_bind,Option.bind_some,closed]
  | step read more _ ih =>
    have less := Nat.lt_of_lt_of_le (cursor_lt read) enough
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ less)
    | succ =>
      rw [walk,read];simp only [Option.bind_eq_bind,Option.bind_some,more]
      exact ih (Nat.le_of_lt_succ less)

def stumble (op cl : Nat) (s : Text) := walk op cl s.length 0 s

theorem stumble_iff : stumble op cl xs = some ys ↔ Match op cl 0 xs ys :=
  ⟨walked,fun ok => ok.replay (Nat.le_refl _)⟩

end JsProof.Test262.HarnessNative
