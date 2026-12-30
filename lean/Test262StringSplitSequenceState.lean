import Test262RegExpTextSeparatorCall
import Test262RegExpArrayCheck
import Test262WorldReplay
import ObjectEnumerate
import Test262StringSplitObject
import Test262StringEditionRealm
import ObjectToPrimitiveLaws
import ObjectGlobalVarWrite

/-! Use one global environment for the named callback arguments,
the accumulating string and the eventual split result. Declare all
four names before evaluating any initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)

structure Head where
  log : String
  start : Text
  separator : String
  note : Text
  delimiter : Text
  cap : String
  mark : Text
  limit : Nat
  result : String
  subject : Text
  trace : Text
  expected : List Datum
  deriving Repr, Lean.ToExpr

def Head.names (p : Head) := [p.log,p.separator,p.cap,p.result]
open Conversion (Hint)

structure Site where
  owner : ObjectId
  fn : ObjectId

structure Sites where
  delimiter : Site
  bound : Site

def Sites.atHint (s : Sites) : Hint → Site
  | .string => s.delimiter
  | .number => s.bound

def Head.entry (p : Head) : Hint → Text
  | .string => p.note
  | .number => p.mark

def Head.answer (p : Head) : Hint → Datum
  | .string => .text p.delimiter
  | .number => .number (.ofNat p.limit)

def declare (h : World) : List String → Option World
  | [] => some h
  | x :: xs => do declare (← GlobalVar.introduce globalId h (key x)) xs

inductive Declared (strict : Bool) : World → List String → World → Prop where
  | done : Declared strict h [] h
  | next : GlobalVar.Introduced globalId strict h (key x) t → Declared strict t xs u →
      Declared strict h (x :: xs) u

theorem declared (ok : declare h xs = some t) (strict : Bool) : Declared strict h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (GlobalVar.introduced head _) (ih tail)

def openLog (p : Head) : Option World := do
  let h ← declare initial p.names
  GlobalVar.place globalId h (key p.log) (text p.start)

def Begun (p : Head) (t : World) :=
  ∃ h, ∀ strict, Declared strict initial p.names h ∧
    GlobalVar.Placed globalId getter strict h (key p.log) (text p.start) t

theorem begun (ok : openLog p = some t) : Begun p t := by
  obtain ⟨h,decls,placed⟩ := Assign.bind_some_iff.mp ok
  exact ⟨h,fun strict => ⟨declared decls strict,GlobalVar.placed _ placed strict⟩⟩

def append (name : String) (suffix : Text) (h : World) : Option World := do
  let (.normal (.primitive (.text old)),t) ← get getter h globalId (key name) (.object globalId) 3
    | none
  guard (Strings.allowed (old ++ suffix))
  GlobalVar.write globalId t (key name) (text old) (text (old ++ suffix))

def Appended (name : String) (suffix : Text) (h u : World) :=
  ∃ old t, Get getter h globalId (key name) (.object globalId) 3 (.normal (text old),t) ∧
    Values.Text.Representable (old ++ suffix) ∧ ∀ strict,
      GlobalVar.Assigned globalId getter strict t (key name) (text old) (text (old ++ suffix)) u

theorem appended (ok : append name suffix h = some u) : Appended name suffix h u := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next old t =>
    obtain ⟨_,size,placed⟩ := Assign.bind_some_iff.mp rest
    exact ⟨old,t,get_iff.mpr read,Strings.allowed_iff.mp (GeneratorMeta.guarded size),
      GlobalVar.assigned _ placed⟩
  next => cases rest

end JsProof.Test262.StringSplitSequence
