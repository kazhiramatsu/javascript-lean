import Test262RegExpGlobalCall

/-! Specialize to the inherited flags accessor while retaining each
property operation and the heap returned by the getter. Its actual
global read controls the branch and the final call count is independent
of the expected assertion operand. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobal
open Objects
open Values (Text Datum)
open StringScripts (State World)
open RegExpFlags (Flag)
open RegExpMatch (resolve Resolved resolved)
open RegExpExecArguments (counted)

abbrev Library := Objects.RegExpMatches.Ops State
variable {ops : Library} {h t : World} {i : ObjectId} {codes subject : Text}

def text (s : Text) := Objects.Value.primitive (.text s)

def obtainFlags (ops : Library) (i : ObjectId) (h : World) : Option (Text × World) := do
  let d ← search h i Strings.Protocol.flags ops.exec.fuel
  if RegExpFlags.builtin ops.flagsGetter (d.map Found.descriptor) then
    let (.normal s,t) ← RegExpFlags.collect ops.exec.getter i ops.exec.fuel RegExpFlags.order h
      | none
    return (s,t)
  else none

structure Inspected (ops : Library) (i : ObjectId) (h : World) (codes : Text) (t : World) :
    Prop where
  read : RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
    Strings.Protocol.flags (.normal (text codes),t)
  inputs : RegExpFlags.Steps ops.exec.getter i ops.exec.fuel RegExpFlags.order h (.normal codes,t)
  global : ∃ a b v, RegExpFlags.Visited ops.exec.getter i ops.exec.fuel .global
      a b v RegExpFlags.order h codes t ∧ codes.contains 103 = Properties.truthy v

theorem inspected (ok : obtainFlags ops i h = some (codes,t)) : Inspected ops i h codes t := by
  obtain ⟨d,search,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next known =>
    obtain ⟨⟨c,u⟩,collected,done⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | typeError | throwValue => cases done
    | normal s =>
      cases done
      have trace := RegExpFlags.collect_iff.mp collected
      refine ⟨⟨d,search_iff.mpr search,?_⟩,trace,RegExpFlags.reads trace .global⟩
      rw [ite_eq_left known]
      exact .object trace
  next => cases rest

def invoke (ops : Library) (i : ObjectId) (h : World) (subject : Text) : Option World := do
  let (.normal s,u) ← Strings.toText ops.exec.strings h (text subject) | none
  let (f,t) ← obtainFlags ops i u
  let (.normal flags,w) ← Strings.toText ops.exec.strings t (text f) | none
  if flags = f then
    let (.normal _,final) ← Objects.RegExpMatches.choose ops i s flags w | none
    return final
  else none

def Invoked (ops : Library) (i : ObjectId) (h : World) (subject : Text) (t : World) :=
  ∃ s u f v w ret, Strings.Coerced ops.exec.strings h (text subject) .string
      ops.exec.strings.codec.asText (.normal s,u) ∧ Inspected ops i u f v ∧
    Strings.Coerced ops.exec.strings v (text f) .string ops.exec.strings.codec.asText (.normal f,w) ∧
    Objects.RegExpMatches.Chosen ops i s f w (.normal ret,t) ∧
    Objects.RegExpMatches.Executed ops h (.object i) (text subject) (.normal ret,t)

theorem invoked (ok : invoke ops i h subject = some t) : Invoked ops i h subject t := by
  obtain ⟨⟨code,u⟩,input,rest⟩ := Assign.bind_some_iff.mp ok
  cases code with
  | typeError | throwValue => cases rest
  | normal s =>
    obtain ⟨⟨f,v⟩,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨k,w⟩,coerced,rest⟩ := Assign.bind_some_iff.mp rest
    cases k with
    | typeError | throwValue => cases rest
    | normal flags =>
      dsimp only at rest
      split at rest
      next eq =>
        subst flags
        obtain ⟨⟨c,z⟩,called,done⟩ := Assign.bind_some_iff.mp rest
        cases c with
        | typeError | throwValue => cases done
        | normal ret =>
          cases done
          have a := Strings.coerce_iff.mp input
          have b := inspected found
          have d := Strings.coerce_iff.mp coerced
          have e := Objects.RegExpMatches.choose_iff.mp called
          exact ⟨s,u,f,v,w,ret,a,b,d,e,.normal a (.normal b.read (.normal d e))⟩
      next => cases rest

theorem branch (hit : Inspected ops i h codes t) (subject : Text) :
    ∃ a b v, RegExpFlags.Visited ops.exec.getter i ops.exec.fuel .global a b v
      RegExpFlags.order h codes t ∧
      (Objects.RegExpMatches.request i subject codes).global = Properties.truthy v := hit.global

end JsProof.Test262.RegExpGlobal
