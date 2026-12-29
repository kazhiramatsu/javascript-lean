import Test262TypedInputRealm

/-!
The object and generator cases fail before any backing buffer is
attached. Reuse the same prefix through both width switches, checking
the original exception constructor, call order and previous writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInput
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
open TypedArrays.ObjectInput (Constructs evaluate)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)
open TypedStaticGate (State Event Memory iteratorKey ordinary errorObject emit exception
  unsupported fresh thrown Threw)

def Source.context : Source → Phase × List Event
  | .getter => (.lookup,[.getIterator])
  | .size => (.length,[.size])
  | .symbol => (.length,[])
  | .invalid => (.lookup,[])
  | .iterator => (.pull .advance,[.openIt,.advance,.advance])

def accepted (s : Source) (a : Attempt) (out : End State) :=
  decide (out.phase = s.context.1 ∧ out.heap.extra.log = s.context.2 ∧
    out.heap.extra.bad = false) && thrown a.testError out

def execute (s : Source) (h : Memory) : List Attempt → Bool
  | [] => true
  | a::tail => match update s h a.write with
    | none => false
    | some t =>
      match evaluate (ops s) .int8 request 10 t with
      | none => false
      | some out => accepted s a out && execute s out.heap tail

def verify (p : Program) := !p.calls.isEmpty && execute p.source (initial p.source) p.calls

structure Derivation (s : Source) (a : Attempt) (e : Element) (h : Memory) (out : End State) :
    Prop where
  action : Constructs (ops s) e request h out
  only : ∀ other, Constructs (ops s) e request h other → other = out
  stopped : out.phase = s.context.1
  trace : out.heap.extra.log = s.context.2
  safe : out.heap.extra.bad = false
  caught : Threw a.testError out

inductive Executed (s : Source) (e : Element) : Memory → List Attempt → Prop where
  | empty : Executed s e h []
  | cons : Updated s h a.write t → Derivation s a e t out → Executed s e out.heap rest →
    Executed s e h (a::rest)

theorem executed {s : Source} {h : Memory} {as : List Attempt}
    (ok : execute s h as = true) (e : Element) : Executed s e h as := by
  induction as generalizing h with
  | nil => exact .empty
  | cons a xs ih =>
    rw [execute] at ok
    cases step : update s h a.write <;> rw [step] at ok
    · cases ok
    rename_i t
    dsimp only at ok
    cases act : evaluate (ops s) .int8 request 10 t <;> rw [act] at ok
    · cases ok
    rename_i out
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨conditions,caught⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨phase,events,safe⟩ := of_decide_eq_true conditions
    have run := (TypedArrays.ObjectInput.evaluated act).before_allocation (fun _ _ => rfl) e
    exact .cons (updated step)
      ⟨run,fun _ other => other.unique run,phase,events,safe,TypedStaticGate.throws_iff.mp caught⟩
      (ih tail)

def Passed (p : Program) :=
  p.calls ≠ [] ∧ ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
    ∀ half, Visits (fun e => Executed p.source e (initial p.source) p.calls)
      (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,ok⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun bad => by rw [bad] at nonempty;cases nonempty),fun flags => ⟨flags.only_passthrough,fun _ =>
    TypedArrayFamily.visits_iff.mpr fun _ _ => executed ok _⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInput
