import Test262TypedJoinFormatObserve
import Test262IteratorFragments

/-!
Diagnostic scope. For every numeric constructor, mutable helper,
byte order, admitted NaN representation and stable decimal Format,
each ordinary map/join comparison agrees with its typed join.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)
open TypedArrayFamily (Family Factory Features)
open TypedColumn (Built normalize image)
open DataViews (History Admits Encoding)
open TypedRange (Sequence sequence)

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  lookup : TypedRange.Lookup "join" TypedJoin.method
    (((TypedColumn.input true p.raw).sample e).request.layout e f)
    (TypedColumn.witness true p.raw e f).capacity
  run : ∀ le, ∃ ns log, Built true p.raw (ns.map Datum.number) e f le log ∧
    Admits DataViews.Update.word log ∧
    ∀ pick, Admits pick log → ∀ r : Format,
      Sequence (Observed (image true p.raw e f le pick log) p.raw r ns) p.rows

structure Passed (p : Program) : Prop where
  rows : p.rows ≠ []
  visits : TypedWindow.Roster .numeric (Visit p)

variable {p : Program} {e : Element} {flags : Features} {f : Factory} {half : Bool}

theorem visit (ok : verify p = true) (env : TypedWindow.Environment flags)
    (selected : f ∈ flags.factories) (kind : e ∈ Family.numeric.elements half) : Visit p e f := by
  rw [verify,Bool.and_eq_true] at ok
  have seen := (Family.numeric.admitted e true).mpr
    ⟨((Family.numeric.admitted e half).mp kind).1,.inl rfl⟩
  have good := (Values.checked_all _ _).mp ok.2 e seen
  obtain ⟨enough,actual⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨TypedJoin.lookup _ _,fun le => ?_⟩
  cases done : project p.raw e with
  | none => rw [done] at actual;cases actual
  | some ns =>
    obtain ⟨ys,values,result⟩ := unpack done
    rw [unwrapped result] at values
    obtain ⟨log,made⟩ := TypedColumn.built (flags:=flags) (f:=f)
      enough values (fun _ => env.mutable) selected le
    exact ⟨ns,log,made,made.admits,fun _ legal => observed ok.1 made legal⟩

theorem sound (ok : verify p = true) : Passed p := by
  refine ⟨?_,fun flags env half => sequence (fun f entry =>
    TypedArrayFamily.visits_iff.mpr (fun _ hit => visit ok env entry hit))⟩
  intro empty
  rw [verify,Bool.and_eq_true,ready,Bool.and_eq_true,Bool.and_eq_true] at ok
  have live := ok.1.1.2
  rw [empty] at live;cases live

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.TypedJoinFormat
