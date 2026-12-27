import Test262ClassPrivateClosedConstruct

/-!
These are diagnostics of a versioned test expectation, not positive
Test262 passes. The observed no-throw branch follows from a successful
second construction. Its block-bodied callback falls through to undefined.
No execution result is claimed about the unreachable tail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def Trial.run (s : Style) (a : Trial) : Option World := do
  let (l,h) ← initial s
  let (i,u) ← construct s l a.stored false h
  observe s l u i a.expected
  let (_,w) ← construct s l a.stored true u
  return w

def callback (s : Style) (l : Layout) (n : Nat) (u : World) :
    Option Classes.Computed := do
  let (_,w) ← construct s l n true u
  return (.normal .undef,w)

def noThrow := "Expected a TypeError to be thrown but no exception was thrown at all"

inductive Report where
  | test262Error (message : String)
  | other

def assertThrowsTypeError (out : Classes.Computed) : Report :=
  match out.1 with
  | .normal _ => .test262Error noThrow
  | _ => .other

def Failure (s : Style) (a : Trial) (w : World) :=
  ∃ l h i u j, initial s = some (l,h) ∧
    Constructed s l a.stored false h i u ∧ Observed s l u i a.expected ∧
    Constructed s l a.stored true u j w ∧ i ≠ j ∧
    callback s l a.stored u = some (.normal .undef,w) ∧
    assertThrowsTypeError (.normal .undef,w) = .test262Error noThrow

variable {s : Style} {a : Trial} {w : World} {p : Program} {message : String}

theorem run_iff : a.run s = some w ↔ Failure s a w := by
  constructor
  · intro ok
    obtain ⟨⟨l,h⟩,ready,ok⟩ := unpack ok
    obtain ⟨⟨i,u⟩,one,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨⟨j,_⟩,two,done⟩ := unpack ok
    cases done
    have first := construct_iff.mp one
    have second := construct_iff.mp two
    refine ⟨_,_,_,_,_,ready,first,(observed_iff first).mp read,second,?_,repack two rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,found,_⟩ := first
    obtain ⟨_,_,_,_,missing,_⟩ := second
    intro same
    cases same
    cases found.symm.trans missing
  · rintro ⟨_,_,_,_,_,ready,first,seen,second,_⟩
    exact repack ready (repack (construct_iff.mpr first) (repack ((observed_iff first).mpr seen)
      (repack (construct_iff.mpr second) rfl)))

def Program.check (message : String) (p : Program) :=
  decide (message = noThrow) && (p.first.run p.style).isSome

theorem check_iff : p.check message = true ↔
    message = noThrow ∧ ∃ w, Failure p.style p.first w := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨msg,ok⟩
    refine ⟨of_decide_eq_true msg,?_⟩
    cases ran : p.first.run p.style with
    | none => rw [ran] at ok; cases ok
    | some _ => exact ⟨_,run_iff.mp ran⟩
  · rintro ⟨msg,_,ok⟩
    rw [run_iff.mpr ok]
    exact ⟨decide_eq_true msg,rfl⟩

def Diagnostic (effective message : String) : Prop :=
  ∃ ts p w, LexedWith lexAll true effective ts ∧ parse ts = some p ∧
    Failure p.style p.first w ∧ message = noThrow

theorem diagnostic {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check message = true) : Diagnostic (script true src) message := by
  obtain ⟨msg,_,failure⟩ := check_iff.mp checked
  exact ⟨_,_,_,lexedWith lexAll bind comment lex true,read,failure,msg⟩
end JsProof.Test262.ClassPrivateClosed
