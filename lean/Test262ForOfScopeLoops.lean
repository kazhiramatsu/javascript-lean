import Test262ForOfScopeProbeLaws
import NumberPrecision

/-!
Loop effects for distinct lexical captures, an indexed list of
closures, a destructured lexical binding and hoisted var. The body
contains only bounded, exact integer additions. Failed lookups reject.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
abbrev Table := List (Nat × Closure)

def assign : Table → Nat → Closure → Table := fun t i f => (i,f)::t

def atIndex : Table → Nat → Option Closure
  | [],_ => none
  | (j,f)::fs,i => if i = j then some f else atIndex fs i

def callAt (h : Memory) (t : Table) (i : Nat) : Option Answer :=
  (atIndex t i).bind fun f => f.invoke h

theorem assigned (h t i f) : callAt h (assign t i f) i = f.invoke h := by
  rw [callAt,assign,atIndex,ite_eq_left rfl]
  rfl

structure Totals where
  memory : Memory
  sum : Nat
  functions : Table

def sumStep (immutable : Bool) (s : Totals) (x : Nat) : Option Totals :=
  if 0 < x ∧ x ≤ 3 ∧ s.sum + x ≤ 2^53 then
    let env := s.memory.fresh [] immutable
    let memory := s.memory.bind immutable (num x)
    let functions := assign s.functions (x-1) ⟨env,.returning⟩
    some ⟨memory,s.sum+x,functions⟩
  else none

theorem sumStep_exact {immutable s x t} (h : sumStep immutable s x = some t) :
    t.sum = s.sum + x ∧ 0 < x ∧ x ≤ 3 ∧
    (Values.Number.ofNat t.sum).finiteUnits = some (false,t.sum*2^1074) ∧
    callAt t.memory t.functions (x-1) = some (.normal (num x)) := by
  rw [sumStep] at h
  split at h
  · rename_i conditions
    obtain ⟨positive,small,exactSum⟩ := conditions
    cases h
    refine ⟨rfl,positive,small,Values.Number.natural_exact exactSum,?_⟩
    dsimp only
    rw [assigned]
    exact sees_own _ _ _ _ [] _
  · cases h

def totals (immutable : Bool) (a b c : Nat) : Option Totals := do
  let start : Totals := ⟨{outside := .tdz},0,[]⟩
  let first ← sumStep immutable start a
  let second ← sumStep immutable first b
  sumStep immutable second c

def readTotals (t : Totals) : Option (List Answer) := do
  let a ← callAt t.memory t.functions 0
  let b ← callAt t.memory t.functions 1
  let c ← callAt t.memory t.functions 2
  pure [.normal (num t.sum),a,b,c]

def sumCalls (immutable : Bool) (a b c : Nat) := (totals immutable a b c).bind readTotals

theorem ordered_sum (immutable : Bool) :
    sumCalls immutable 1 2 3 = some [.normal (num 6),.normal (num 1),.normal (num 2),
      .normal (num 3)] := rfl

def bindNext (table : Table) (f : Closure) : Table :=
  assign table (if (atIndex table 0).isNone then 0 else 1) f

def select (outside a b : Atom) : Option (List Answer) := do
  let pair := collect globals false { outside := .initialized outside } [a,b]
  let t := pair.2.foldl bindNext []
  let first ← callAt pair.1 t 0
  let second ← callAt pair.1 t 1
  pure [first,second]

theorem select_both (outside a b : Atom) :
    select outside a b = some [.normal a,.normal b] := rfl

/-- A lexical destructuring binds x to the first nested item. Only
the outer var value retains its value outside. Missing typeof x is
handled separately from an uninitialized lexical x. -/
def destructured (value : Atom) : Option (List Answer) := do
  let start : Memory := { outside := .tdz }
  let env := start.fresh [] false
  let inner := start.bind false value
  let output ← load inner env
  let restored : Environment := []
  let none := AsyncNamedScope.get restored | none
  pure [.normal undefinedText,output]

theorem restored (x : Atom) : destructured x = some [.normal undefinedText,.normal x] := rfl

def readVar (xs : List Atom) : Option (List Answer) := do
  let start : Memory := { outside := .initialized .undef }
  let bound := xs.foldl Memory.outerWrite start
  let actual ← load bound globals
  pure [actual,.normal (num 1)]

theorem repeated (x y : Atom) :
    readVar [x,y] = some [.normal y,.normal (num 1)] := rfl

theorem redeclaration (x : Atom) :
    readVar [x] = some [.normal x,.normal (num 1)] := rfl

end JsProof.Test262.ForOf.Lexical
