import Test262ArrayLockedVisits

/-!
The no-flag cases use Reflect.set or compare Reflect.defineProperty
with Object.defineProperty. The ordinary assignment profiles require
the exact Script mode. Both branches preserve the nonextensible array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

def Action.mode : Action → Option Bool
  | .assign strict _ => some strict
  | _ => none

def Action.accept : Action → Bool
  | .assign _ _ => true
  | .reflect _ expected => decide (expected = .flag false)
  | .define entries expected =>
    decide (expected = .flag false ∧ 0 < entries.length ∧ entries.length ≤ maxLength)

def Action.Correct : Action → Prop
  | .assign strict v =>
      Arrays.Locked.result strict (.primitive v) =
        if strict then .typeError else .normal (.primitive v)
  | .reflect _ expected => expected = .flag false
  | .define entries expected =>
    expected = .flag false ∧ 0 < entries.length ∧
    Each.Complete entries (fun d => d.fields.valid = true) ∧
    Objects.Properties.Method.reflect.result 2 false = .normal (.primitive expected) ∧
    Objects.Properties.Method.object.result 2 false = .typeError

theorem Action.accept_iff {a : Action} : a.accept = true ↔ a.Correct := by
  cases a with
  | assign strict v => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | reflect => exact decide_eq_true_iff
  | define entries expected =>
    constructor
    · intro ok
      obtain ⟨rfl,nonempty,bound⟩ := of_decide_eq_true ok
      exact ⟨rfl,nonempty,Each.complete bound (fun d _ => d.valid),rfl,rfl⟩
    · rintro ⟨eq,present,covered,_⟩
      exact decide_eq_true ⟨eq,present,covered.bounded⟩

def verify (mode : Option Bool) (p : Program) :=
  decide (p.action.mode = mode ∧ p.present = .flag false ∧
    0 < p.makers.length ∧ p.makers.length ≤ maxLength) &&
    p.action.accept && p.makers.all p.safe

structure Passed (mode : Option Bool) (p : Program) : Prop where
  matchesMode : p.action.mode = mode
  hasOwn : p.present = .flag false
  nonempty : 0 < p.makers.length
  correct : p.action.Correct
  complete : Each.Complete p.makers (PerFactory p)
  within : ∀ f ∈ p.makers, f.good = true

variable {p : Program} {mode : Option Bool}

theorem verify_iff : verify mode p = true ↔ Passed mode p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Action.accept_iff,
    Values.checked_all]
  constructor
  · rintro ⟨⟨⟨same,result,present,small⟩,correct⟩,ok⟩
    exact ⟨same,result,present,correct,Each.complete small (fun _ mem => examined (ok _ mem)),
      fun _ mem => (Bool.and_eq_true_iff.mp (ok _ mem)).1⟩
  · intro ok
    refine ⟨⟨⟨ok.matchesMode,ok.hasOwn,ok.nonempty,ok.complete.bounded⟩,ok.correct⟩,?_⟩
    intro f mem
    obtain ⟨o,made,ready,covered⟩ := ok.complete.covered f mem
    rw [Program.safe,Bool.and_eq_true,Values.checked_all]
    exact ⟨ok.within f mem,fun i valid =>
      decide_eq_true ⟨(covered.covered i valid).1,(covered.covered i valid).2.1⟩⟩

theorem Passed.assigned {strict : Bool} {v f i} (ok : Passed mode p)
    (method : p.action = .assign strict v) (mem : f ∈ p.makers) (index : i ∈ p.indices f) :
    mode = some strict ∧ ∃ o, Made f o ∧ (close o).own (indexKey i) = none ∧
      ∀ {S : Type} (s : S) (hooks : Compound.Property.Hooks S),
        let h := Arrays.Locked.realm s (close o)
        Executes (Arrays.Locked.actions hooks strict i (.primitive v)) h
          (if strict then .typeError else .normal (.primitive v),h) ∧
        Get hooks.calls h 2 lengthKey (.object 2) h.nodes.length
          (.normal (.primitive (.number (.ofNat f.size))),h) := by
  obtain ⟨o,made,_,all⟩ := ok.complete.covered f mem
  have rejected := (all.covered i index).2.2
  refine ⟨?_,o,made,(rejected Unit).absent,?_⟩
  · rw [← ok.matchesMode,method];rfl
  · intro S s hooks
    exact ⟨(rejected S).assign s hooks strict _,(rejected S).length s hooks.calls⟩

theorem Passed.reflect {v result f i} (ok : Passed mode p)
    (method : p.action = .reflect v result) (mem : f ∈ p.makers)
    (index : i ∈ p.indices f) :
    result = .flag false ∧ ∃ o, Made f o ∧ (close o).own (indexKey i) = none ∧
      ∀ {S : Type} (s : S) (call : Calls S), let h := Arrays.Locked.realm s (close o)
        Set call h 2 (indexKey i) (.primitive v) (.object 2) h.nodes.length (.normal false,h) ∧
        Get call h 2 lengthKey (.object 2) h.nodes.length
          (.normal (.primitive (.number (.ofNat f.size))),h) := by
  obtain ⟨o,made,_,all⟩ := ok.complete.covered f mem
  have rejected := (all.covered i index).2.2
  have correct := ok.correct
  rw [method,Action.Correct] at correct
  refine ⟨correct,o,made,(rejected Unit).absent,?_⟩
  intro S s call
  exact ⟨(rejected S).reflect s call _,(rejected S).length s call⟩

theorem Passed.defined {entries result f i} (ok : Passed mode p)
    (method : p.action = .define entries result) (mem : f ∈ p.makers)
    (index : i ∈ p.indices f) :
    ∃ o, Made f o ∧ ∀ {S : Type} (s : S) (call : Calls S), Each.Complete entries fun d =>
      let h := d.heap s o
      Objects.Properties.defineProperty .reflect (descriptorHooks call) h h.nodes.length
        (.object 2) (indexKey i) (.object 5) = some (.normal (.primitive result),h) ∧
      Objects.Properties.defineProperty .object (descriptorHooks call) h h.nodes.length
        (.object 2) (indexKey i) (.object 5) = some (.typeError,h) ∧
      Get call h 2 lengthKey (.object 2) h.nodes.length
        (.normal (.primitive (.number (.ofNat f.size))),h) ∧
      (close o).own (indexKey i) = none := by
  obtain ⟨o,made,_,all⟩ := ok.complete.covered f mem
  have correct := ok.correct
  rw [method,Action.Correct] at correct
  obtain ⟨rfl,_,checked,_⟩ := correct
  refine ⟨o,made,?_⟩
  intro S s call
  have rejected := (all.covered i index).2.2 S
  refine Each.complete checked.bounded ?_
  intro d _
  obtain ⟨_,reflect,length,_,absent⟩ := rejected.define s call d .reflect
  exact ⟨reflect,(rejected.define s call d .object).2.1,length,absent⟩

def Pass (mode : Option Bool) (strict : Bool) (effective : String) : Prop :=
  (mode = none ∨ mode = some strict) ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed mode p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify none p = true) (strict : Bool) :
    Pass none strict (script strict src) :=
  ⟨.inl rfl,ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩

theorem passOne {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify (some strict) p = true) : Pass (some strict) strict (script strict src) :=
  ⟨.inr rfl,ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayLocked
