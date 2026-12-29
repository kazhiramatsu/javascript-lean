import Test262TypedAnswer
import Test262TypedSameType
import Test262ObjectBoxNumbers

/-!
The maps handled here have pure callbacks and return representable primitive elements. Filter predicate results can be arbitrary captured values. Result allocation and actual index writes are justified separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

abbrev Tokens := Lex.Tokens
def lexAll := TypedAnswer.lexAll

inductive Area where
  | plain | compare
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | constant (x : V)
  | arg
  | above (bound : Datum)
  | times (factor : Datum)
  deriving Repr, Lean.ToExpr

def Body.apply (x : Datum) : Body → Option V
  | .constant v => some v
  | .arg => some (.primitive x)
  | .above d => match x,d with
    | .number a,.number b => some (flag (b.lt a))
    | .big a,.big b => some (flag (decide (b < a)))
    | _,_ => none
  | .times d => match x,d with
    | .number a,.number b => do return .primitive (.number (← ObjectBox.numeric true a b))
    | .big a,.big b => some (.primitive (.big (a*b)))
    | _,_ => none

inductive Check where
  | separate
  | count (n : Nat)
  | same
  | values (column : Column)
  | indices (column : Column)
  | independent (n : Nat)
  | blank (n : Nat)
  | noExtras (n : Nat)
  deriving Repr, Lean.ToExpr

structure Trial where
  mapped : Bool
  body : Body
  goal : Check
  deriving Repr, Lean.ToExpr

def Trial.asMethod (q : Trial) : Method := if q.mapped then .map else .filter

def Trial.opening (q : Trial) : TypedAnswer.Trial :=
  ⟨q.asMethod,.fixed .undef,.undef,none,none⟩

def mapped : Body → Column → Option Column
  | _,[] => some []
  | b,x::xs => do
    let .primitive value ← b.apply x | none
    return value :: (← mapped b xs)

def filtered : Body → Column → Option Column
  | _,[] => some []
  | b,x::xs => do
    let answer ← b.apply x
    let tail ← filtered b xs
    return if ArrayCallback.truth answer then x::tail else tail

def Trial.values (q : Trial) (xs : Column) :=
  if q.mapped then TypedTransform.mapped q.body xs else filtered q.body xs

def Check.agrees (xs ys : Column) : Check → Bool
  | .separate => true
  | .count n | .independent n | .noExtras n => decide (ys.length = n)
  | .blank n => decide (xs = [] ∧ ys.length = n)
  | .same => decide (ys = xs)
  | .values zs | .indices zs => decide (ys = zs)

def Check.area : Check → Area
  | .same | .values _ => .compare
  | _ => .plain

def unchanged (fam : Family) (ys : Column) :=
  (fam.elements true).all fun k => decide (normalize k ys = some ys)

def Trial.good (area : Area) (fam : Family) (xs : Column) (q : Trial) :=
  (q.values xs).any fun ys =>
    decide (q.goal.area = area ∧ ys.length ≤ 10 ∧ (q.mapped = true → ys.length = xs.length)) &&
    q.goal.agrees xs ys && (decide (ys = xs) || unchanged fam ys)

inductive CallsFor where
  | explicit (qs : List Trial)
  | iterate (rows : List V) (goal : Check)
  deriving Repr, Lean.ToExpr

def capture (goal : Check) (v : V) : Trial := ⟨false,.constant v,goal⟩

def CallsFor.trials : CallsFor → List Trial
  | .explicit qs => qs
  | .iterate rows goal => rows.map (capture goal)

structure Program where
  family : Family
  seed : Seed
  calls : CallsFor
  deriving Repr, Lean.ToExpr

def Program.xs (p : Program) := p.seed.cells p.family

def Program.ready (p : Program) (k : Element) :=
  p.seed.source.valid k && decide (p.seed.source.cells k = p.xs)

def verify (area : Area) (p : Program) :=
  decide (p.xs.length ≤ 10 ∧ p.calls.trials.isEmpty = false ∧ p.calls.trials.length ≤ 16) &&
    (p.family.elements true).all p.ready && unchanged p.family p.xs &&
    p.calls.trials.all (Trial.good area p.family p.xs)
end JsProof.Test262.TypedTransform
