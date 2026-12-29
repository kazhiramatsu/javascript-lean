import Test262TypedInputCellsStorage

/-!
A missing first property fails ToBigInt before key 2 is reached.
Numeric sources instead write NaN or zero twice before reading the getter,
converting its object or encountering the symbol. The source assignments
to 0 and 1, when present, are independently checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)

def place (p : Program) : Place :=
  let i := (initial p).nodes.length
  ⟨i,i+1,p.length⟩

def stop (p : Program) : Phase × List Event :=
  if p.big && !p.initialized then (.put,[])
  else match p.hazard with
    | .getter => (.read,[.getter])
    | .object => (.put,[.valueOf])
    | .symbol => (.put,[])

abbrev Checked (p : Program) (out : End State) :=
  p.family ≠ .all ∧ (p.initialized = true → p.big = true) ∧
  p.length ≤ 10 ∧ 2 < p.length ∧
  out.phase = (stop p).1 ∧ out.heap.extra.log = (stop p).2 ∧
  out.heap.extra.bad = false ∧ out.heap.extra.place = some (place p) ∧
  out.heap.extra.raw = writes p ∧ out.heap.extra.raw.length ≤ (place p).count

def verify (p : Program) :=
  match prepare p with
  | none => false
  | some h =>
    match evaluate (ops p.big call) .int8 request 24 h with
    | none => false
    | some out => decide (Checked p out) && raised p.testError out

structure Script (p : Program) (h : Memory) (out : End State) (e : Element) : Prop where
  initialized : Prepared p h
  kind : TypedArrayWrite.isBig e = p.big
  execution : Constructs (ops p.big call) e request h out
  only : ∀ other, Constructs (ops p.big call) e request h other → other = out
  control : Checked p out
  exception : Raised p.testError out
  writes : Stored (place p) e out.heap.extra.raw (expected p e)

def Passed (p : Program) :=
  ∃ h out, ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
    ∀ half, Visits (Script p h out) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases before : prepare p <;> rw [before] at ok
  · cases ok
  rename_i h
  dsimp only at ok
  cases ran : evaluate (ops p.big call) .int8 request 24 h <;> rw [ran] at ok
  · cases ok
  rename_i out
  obtain ⟨control,threw⟩ := Bool.and_eq_true_iff.mp ok
  have done : Checked p out := of_decide_eq_true control
  obtain ⟨family,_,small,_,_,_,_,_,raw,room⟩ := done
  refine ⟨h,out,fun flags => ⟨flags.only_passthrough,fun half =>
    TypedArrayFamily.visits_iff.mpr ?_⟩⟩
  intro e supported
  have tag := member family supported
  have execution := (compatible _ _ _ e).construction (TypedArrays.ObjectInput.evaluated ran)
  refine ⟨prepared before,tag,execution,fun _ other => other.unique execution,
    of_decide_eq_true control,caught threw,stored small room ?_⟩
  rw [raw];exact normalized p tag

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInputCells
