import Test262SmTypedSearchRead

/-!
ECMA-262 §§23.2.3.17 and 23.2.3.20. Both windows start at natural zero. The typed search trace uses actual indexed HasProperty and Get with arbitrary callbacks. A hit returns positive zero, a miss returns negative one. SameValue still distinguishes the signs of zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSearch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open Values (Datum Number)
open TypedArrayIndex (Snapshot)
open TypedArrays.Search (Invoked run)
open TypedSearch (Stored backing)
open TypedArrayWrite (Layout State)

open TypedSearch (reply Converted)

def positive : V := .primitive (.number .posZero)
def miss : V := .primitive (.number (.ofInt (-1)))
def equalLane (p : Program) (y : Datum) :=
  ArraySearch.equal p.method (.primitive y) (.primitive (numberValue p.needle))
def answer (p : Program) (y : Datum) := if equalLane p y then positive else miss

theorem offset : ArraySearch.truncate .negZero = .natural 0 := rfl

theorem single (p : Program) (y : Datum) :
    run (p.query.problem [y] (reply .negZero)) false = (Objects.Completion.normal (answer p y),false) := by
  cases p with
  | mk x v n rev z =>
    cases rev
    · let p := Program.mk x v n false z
      change (Objects.Completion.normal (ArraySearch.answer .indexOf
        (if equalLane p y then some 0 else none)),false) = (Objects.Completion.normal (answer p y),false)
      rw [answer]
      cases equalLane p y <;> rfl
    · let p := Program.mk x v n true z
      change (Objects.Completion.normal (ArraySearch.answer .lastIndexOf
        (if equalLane p y then some 0 else none)),false) = (Objects.Completion.normal (answer p y),false)
      rw [answer]
      cases equalLane p y <;> rfl

def Searched (p : Program) (y : Datum) (a : Snapshot) (v : V) :=
  ∀ cb : Calls Unit, ∀ h : Store, ∀ fuel,
    Invoked (backing a cb h fuel) (p.query.problem [y] (reply .negZero)) false (Objects.Completion.normal v,false)

theorem result_iff {p y a v} (stored : Stored a [y]) :
    Searched p y a v ↔ answer p y = v := by
  constructor
  · intro ok
    have trace := (ok deny FunctionNew.start 0).runs
    rw [single] at trace
    cases trace
    rfl
  · intro ok cb h fuel
    have fit : p.query.small [y] (reply .negZero) = true := by
      cases p with | mk _ _ _ rev _ => cases rev <;> rfl
    refine (TypedArrays.Search.run_iff (TypedSearch.captures stored fit cb h fuel)).mp ?_
    rw [single,ok]

theorem signs (p : Program) (y : Datum) :
    HarnessSelf.equal (answer p y) p.expected = true ↔
      equalLane p y = true ∧ p.negative = false := by
  rw [answer,Program.expected]
  cases equalLane p y <;> cases p.negative <;> decide

structure Finished (p : Program) (y : Datum) (le : Bool) (h : Store)
    (t : State Unit) (v : V) : Prop where
  write : Written le h p.value y t
  lookup : Lookup p
  index : Converted p.query.start (reply .negZero)
  execution : Searched p y ((cell le).snapshot t) v
  agrees : v = p.expected

def Runs (p : Program) := ∀ le h, ∃ y t v, Finished p y le h t v
def approved (p : Program) :=
  match TypedColumn.lane .uint8 (numberValue p.value) with
  | none => false
  | some y => HarnessSelf.equal (answer p y) p.expected

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  unfold approved
  constructor
  · intro ok le h
    cases cast : TypedColumn.lane .uint8 (numberValue p.value) with
    | none => rw [cast] at ok;cases ok
    | some y =>
      rw [cast] at ok
      obtain ⟨t,ops⟩ := written (TypedColumn.lane_iff.mp cast) le h
      exact ⟨y,t,answer p y,ops,found p,.numeric rfl,(result_iff ops.column).mpr rfl,
        (HarnessSelf.same_iff ..).mp ok⟩
  · intro ok
    obtain ⟨y,t,v,ops⟩ := ok true FunctionNew.start
    rw [TypedColumn.lane_iff.mpr ops.write.converted]
    exact (HarnessSelf.same_iff ..).mpr (((result_iff ops.write.column).mp ops.execution).trans ops.agrees)

theorem returned_positive {p y le h t v} (ok : Finished p y le h t v) :
    v = positive ∧ p.negative = false ∧ equalLane p y = true := by
  have observed := (result_iff ok.write.column).mp ok.execution
  have both := (signs p y).mp ((HarnessSelf.same_iff ..).mpr (observed.trans ok.agrees))
  exact ⟨observed.symm.trans (ite_eq_left both.1),both.2,both.1⟩

end JsProof.Test262.SmTypedSearch
