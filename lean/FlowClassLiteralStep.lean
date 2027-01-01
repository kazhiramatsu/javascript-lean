import FlowClassLiteralVerify
import FlowClassJournal

/-! Each statement emits zero or one observation. Both operands of a
    comparison run in order. Only the precondition of an ordinary
    property write differs between the two lowering modes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

abbrev Log := List Observation

def assignName (x : String) (p : Code V) : Code Log :=
  p.bind fun v => (save x v).bind fun _ => .done []

def stamp (p : Code Unit) (tag : Log) : Code Log :=
  p.bind fun _ => .done tag

def compare (a b : Term) (test : V → V → Bool) (note : V → V → Observation) : Code Log :=
  (term a).bind fun x => (term b).bind fun y =>
    insist (test x y) (.done [note x y])

def instruction (requireOwn helper : Bool) : Statement → Code Log
  | .declare _ none => .done []
  | .declare x (some e) => assignName x (initialValue e)
  | .assign x es => assignName x (literal es)
  | .write x k v => stamp (write requireOwn x k v) []
  | .evaluate src => (evalText src).bind fun _ => .done []
  | .discard es => (literal es).bind fun _ => .done []
  | .same a b => compare a b Test262.Properties.same .same
  | .guardEq a b => compare a b DescriptorScripts.strictEq .legacy
  | .different a b => compare a b (fun x y => decide (DescriptorScripts.strictEq x y = false)) .different
  | .own direct x k => stamp (own direct x k) [.own]
  | .verify x k e => stamp (verify helper x k e) [.helper]

def pack (r : Next) : Log × Store := (r.2.toList,r.1)

theorem named {p : Code V} {h out} (seen : effect p h = out) (x : String) :
    effect (assignName x p) h =
      (do
        let (v,a) ← out
        return (← bind a x v,none)).map pack := by
  rw [assignName,sequence,seen]
  cases out with
  | none => rfl
  | some r =>
    rcases r with ⟨v,a⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,saved]
    cases bind a x v <;> rfl

theorem stamped {p : Code Unit} {h out} (seen : effect p h = Option.map receipt out)
    (note : Option Observation) :
    effect (stamp p note.toList) h =
      (do return (← out,note)).map pack := by
  rw [stamp,sequence,seen]
  cases out <;> rfl

theorem compared (a b test note h) :
    effect (compare a b test note) h =
      (do
        let (x,m) ← a.eval h
        let (y,t) ← b.eval m
        guard (test x y)
        return (t,some (note x y))).map pack := by
  rw [compare,sequence,term_effect]
  cases a.eval h with
  | none => rfl
  | some r =>
    rcases r with ⟨x,m⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,term_effect]
    cases b.eval m with
    | none => rfl
    | some s =>
      rcases s with ⟨y,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases test x y <;> rfl

theorem step_effect (helper s h) :
    effect (instruction true helper s) h = (step helper h s).map pack := by
  cases s with
  | declare x init =>
    cases init with
    | none => rfl
    | some i => exact named (init_effect i h) x
  | assign x es => exact named (built_effect es h) x
  | write x k v => exact stamped (write_effect x k v h) none
  | own direct x k => exact stamped (owned direct x k h) (some .own)
  | verify x k e => exact stamped (verified helper x k e h) (some .helper)
  | evaluate src =>
    rw [instruction,sequence,eval_effect,step]
    cases evaluate h src <;> rfl
  | discard es =>
    rw [instruction,sequence,built_effect,step]
    cases build h es <;> rfl
  | same a b => exact compared a b Test262.Properties.same .same h
  | guardEq a b => exact compared a b DescriptorScripts.strictEq .legacy h
  | different a b =>
    rw [instruction,compared,step]
    cases a.eval h with
    | none => rfl
    | some r =>
      rcases r with ⟨x,m⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases b.eval m with
      | none => rfl
      | some s =>
        rcases s with ⟨y,t⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases DescriptorScripts.strictEq x y <;> rfl

end JsProof.Test262.ObjectLiteral.LiteralFlow
