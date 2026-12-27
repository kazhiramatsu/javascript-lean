import Test262StringPoisonDispatch

/-! A sequence of fresh allocations, reference changes and observations.
Reassignment changes the current binding. The existing heap survives
even when the previous search object is no longer reachable from it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringPoison
open Objects
open Values (Datum Text)
open StringScripts (Expected)

inductive Statement where
  | protect (text : Text)
  | bind (name : String) (value : Literal)
  | define (name : String) (k : Key) (attr : StringFlags.Attribute)
  | overwrite (name : String) (entries : Entries)
  | assertThrows (name : String) (expected : Expected)
  | reset
  | capture (d : Datum)
  | count (n : Nat)
  deriving Repr, Lean.ToExpr

def poison (text : Text) := Literal.ordinary [(Conversion.toStringKey,.blocked true text)]

def step (s : Frame) : Statement → Option Frame
  | .protect text => do
    let (p,t) ← load s (poison text)
    return {t with poison := some p}
  | .bind name literal => do
    let (i,t) ← load s literal
    return {t with names := (name,i) :: t.names}
  | .define name k attr => do
    let i ← s.ref name
    let t ← StringFlags.define s.realm i k attr
    return {s with realm := t}
  | .overwrite name entries => do overwrite s (← s.ref name) entries
  | .assertThrows name expected => invoke s name expected
  | .reset => some (s.put (reset s.heap))
  | .capture d => some {s with realm.scope.captured := d}
  | .count n => if s.heap.extra.count "called" = n then some s else none

inductive Step (s : Frame) : Statement → Frame → Prop where
  | protect : Loaded s (poison text) p t → Step s (.protect text) {t with poison := some p}
  | bind : Loaded s literal i t →
      Step s (.bind name literal) {t with names := (name,i) :: t.names}
  | define : s.ref name = some i → StringFlags.Defined s.realm i k attr t →
      Step s (.define name k attr) {s with realm := t}
  | overwrite : s.ref name = some i → Overwritten s i entries u →
      Step s (.overwrite name entries) u
  | check : Invoked s name expected u → Step s (.assertThrows name expected) u
  | reset : Step s .reset (s.put (reset s.heap))
  | capture : Step s (.capture d) {s with realm.scope.captured := d}
  | count : s.heap.extra.count "called" = n → Step s (.count n) s

theorem stepped (ok : step s cmd = some u) : Step s cmd u := by
  cases cmd with
  | protect =>
    obtain ⟨⟨i,t⟩,hit,finish⟩ := Assign.bind_some_iff.mp ok
    cases finish
    exact .protect (loaded hit)
  | bind =>
    obtain ⟨⟨i,t⟩,hit,finish⟩ := Assign.bind_some_iff.mp ok
    cases finish
    exact .bind (loaded hit)
  | define =>
    obtain ⟨i,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,hit,finish⟩ := Assign.bind_some_iff.mp rest
    cases finish
    exact .define found (StringFlags.defined hit)
  | overwrite =>
    obtain ⟨i,found,rest⟩ := Assign.bind_some_iff.mp ok
    exact .overwrite found (overwritten rest)
  | assertThrows => exact .check (invoked ok)
  | reset => cases ok; exact .reset
  | capture => cases ok; exact .capture
  | count =>
    rw [step] at ok
    split at ok
    next eq => cases ok; exact .count eq
    next => cases ok

def run : List Statement → Frame → Option Frame
  | [],s => some s
  | cmd :: cmds,s => do run cmds (← step s cmd)

inductive Runs : List Statement → Frame → Frame → Prop where
  | nil : Runs [] s s
  | cons : Step s cmd t → Runs cmds t u → Runs (cmd :: cmds) s u

theorem runs (ok : run cmds s = some u) : Runs cmds s u := by
  induction cmds generalizing s with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def tested : Statement → Bool
  | .assertThrows .. => true
  | _ => false

structure Program where
  commands : List Statement
  expected : Nat
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  p.commands.any tested && decide (p.expected = 0) && (run p.commands {}).any monitor

def Verified (p : Program) :=
  StringEdition.Listed .replaceAll ∧ p.commands.any tested = true ∧
    ∃ u, Runs p.commands {} u ∧ Protected u ∧ u.heap.extra.count "poisoned" = p.expected

theorem verified (hit : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at hit
  refine ⟨StringEdition.listed _,hit.1.1,?_⟩
  have success := hit.2
  cases eq : run p.commands {} with
  | none => rw [eq] at success; cases success
  | some t =>
    rw [eq] at success
    have ok := protected_final (s:=t) success
    exact ⟨t,runs eq,ok,ok.1.trans (of_decide_eq_true hit.1.2).symm⟩

end JsProof.Test262.StringPoison
