import Test262SmTypedOwnRead

/-!
Prototype and constructor identity control the observed branch. Both callback paths must succeed on the pinned frozen roster.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


def Program.before (p : Program) := p.distinct && p.copy && p.subarray && p.set

def Program.expected (p : Program) (b : Bool) := if b then p.native else p.other

def Program.check (p : Program) (b : Bool) :=
  HarnessSelf.equal (str "BYTES_PER_ELEMENT") (.primitive (.text p.first)) &&
  HarnessSelf.equal (str "constructor") (.primitive (.text p.second)) &&
  HarnessSelf.equal (num (amount b)) (num (p.expected b))

def approved (p : Program) := p.before && p.check true && p.check false

structure CheckedValues (p : Program) (b : Bool) : Prop where
  first : str "BYTES_PER_ELEMENT" = .primitive (.text p.first)
  second : str "constructor" = .primitive (.text p.second)
  count : num (amount b) = num (p.expected b)

theorem check_iff {p : Program} {b} : p.check b = true ↔ CheckedValues p b := by
  rw [Program.check,Bool.and_eq_true,Bool.and_eq_true,HarnessSelf.same_iff,
    HarnessSelf.same_iff,HarnessSelf.same_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.first,h.second⟩,h.count⟩⟩

structure Body (p : Program) (c : Ctor) : Prop where
  bound : SmTypedShell.Bound c
  root : (SmTypedShell.functionObject c).prototype = some 2
  prototype : (child c).prototype = some 3
  inherited : ∀ q : Query, (child c).own (.string q.units) = none
  own : CheckedChild c (child c)
  outcome : CheckedValues p (special c)

structure Runs (p : Program) : Prop where
  setup : Start
  first : p.distinct = true ∧ p.copy = true ∧ p.subarray = true ∧ p.set = true
  callbacks : Traversed (p.check true) (p.check false)
  each : ∀ c ∈ roster .any, Body p c

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Program.before,
      Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨d,a⟩,b⟩,c⟩,on⟩,off⟩
    refine ⟨begun,⟨d,a,b,c⟩,traced on off,?_⟩
    intro k _
    refine ⟨SmTypedShell.bound _,rfl,(visible k).1,noInherited k,
      orderedChild (List.Perm.refl _),check_iff.mp ?_⟩
    cases special k
    · exact off
    · exact on
  · intro ok
    obtain ⟨d,a,b,c⟩ := ok.first
    have both := traced_iff.mp ok.callbacks
    exact ⟨⟨⟨⟨⟨d,a⟩,b⟩,c⟩,both.1⟩,both.2⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedOwn
