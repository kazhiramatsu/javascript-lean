import Test262TypedInternalKeys

/-!
The only supported factory is passthrough, so intermediate byte copies
in the harness cannot inadvertently read the shadowed length. Join
performs a numeric loop. Slice copies bytes to a valid fresh witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedCallbackLength (Installation Shadow parent concrete installation chain)
open TypedCallbackLength.Read (prologue namedDescriptor proto view fixedFactory)
open Properties (Applied)
open Assign (lengthKey)
open TypedArrays.Window (Method Request Span Bound)
open TypedWindow (output rebase post)

def sliced (x y : Datum) : TypedWindow.Row :=
  ⟨⟨.slice,.undef,.undef⟩,[x,y]⟩

def accepted (a : Input) : Action → Bool
  | .slice x y => TypedWindow.Row.check a .absent (sliced x y)
  | .join =>
    match TypedJoin.fold [44] 0 [] a.cells with
    | some s => decide (s ≠ [])
    | _ => false

def verify (p : Program) :=
  (p.input.sample.check && decide (p.input.cells.length ≤ 10 ∧ p.reads = 0)) &&
    accepted p.input p.action

def Rendered (a : Snapshot) :=
  let d := TypedJoin.Separator.primitive .undef
  let h := TypedJoin.initial d
  ∃ s n, s ≠ [] ∧ TypedJoin.Executed a d (.normal s,h) ∧
    Visits (TypedJoin.ops (TypedJoin.convert d) a) ⟨a.record.id,n,[44]⟩ h 0 []
      (.normal s,h) n ∧ ∀ start, count 0 n start = start

def Done (a : Input) (e : Element) (le : Bool) (mem : Bytes) : Action → Prop
  | .join =>
    TypedRange.Lookup "join" TypedJoin.method (a.sample.request.layout e .passthrough)
      (a.sample.record e .passthrough).capacity ∧
    Rendered (a.sample.snapshot e .passthrough le mem)
  | .slice x y =>
    let w := original a e .passthrough
    ∃ cut t, TypedWindow.Observed a e .passthrough le mem .absent (sliced x y) cut t ∧
      TypedArrays.Window.Copied w (output w cut .slice) cut (rebase mem)
        (post w cut (rebase mem) .slice) ∧
      Outside ⟨output w cut .slice,le,post w cut (rebase mem) .slice⟩ 2

theorem done {a : Input} {action : Action} {e : Element} {le : Bool} {mem : Bytes}
    (ready : TypedArrayIndex.Prepared a.sample e .passthrough le mem)
    (small : a.cells.length ≤ 10) (ok : accepted a action = true) :
    Done a e le mem action := by
  cases action with
  | slice x y =>
    obtain ⟨cut,t,observed⟩ := TypedWindow.successful ready small (r:=sliced x y) (env:=.absent) ok
    exact ⟨cut,t,observed,TypedWindow.copied _ _ _ _ _,outside (n:=2) observed.size
      (Nat.le_refl _) (by decide)⟩
  | join =>
    cases hit : TypedJoin.fold [44] 0 [] a.cells with
    | none => rw [accepted,hit] at ok;cases ok
    | some s =>
      rw [accepted,hit] at ok
      let d := TypedJoin.Separator.primitive .undef
      let snap := a.sample.snapshot e .passthrough le mem
      have live : snap.record.length = some a.cells.length := ready.length
      have reads := TypedJoin.readFrom (a:=snap) (TypedJoin.indexed small ready)
      have trace := TypedJoin.visited (conv:=TypedJoin.convert d) (h:=TypedJoin.initial d)
        reads (Nat.zero_add _).symm hit
      exact ⟨TypedJoin.lookup _ _,s,a.cells.length,of_decide_eq_true ok,
        TypedJoin.joined live (TypedJoin.indexed small ready) rfl hit,trace,fun n =>
          typedReads n trace (Nat.le_trans small (by decide)) (Nat.zero_le _)⟩

structure Passed (p : Program) : Prop where
  direct : ∀ flags : Features, flags.direct = [.passthrough]
  calls : p.reads = 0
  run : ∀ half le, TypedArrayFamily.Visits (fun e =>
    Installed e (key p.action.name) ∧ ∃ mem,
      TypedArrayIndex.Prepared p.input.sample e .passthrough le mem ∧
      Done p.input e le mem p.action) (p.input.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨first,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sample,limits⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨small,calls⟩ := of_decide_eq_true limits
  refine ⟨Features.only_passthrough,calls,fun half le =>
    TypedArrayFamily.visits_iff.mpr (fun e choose => ?_)⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (k:=e) (flags:=⟨false,false,false⟩)
    (f:=.passthrough) (half:=half) sample choose (.head _) le
  exact ⟨installed _ (different p.action),mem,ready,done ready small checked⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInternal
