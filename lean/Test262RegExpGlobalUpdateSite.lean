import Test262RegExpStrictResetRead

/-! A fresh global RegExp with a successful explicit assignment.
The match call performs ordinary method and inherited symbol lookup
before using the standard dynamic RegExpExec collector. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpGlobalUpdate
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpStrictReset (Method protocol dispatch)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpMatchReject (put written)
open StringScripts (getter)
open Strings.Protocol (run Executed getV)

structure Site where
  letter : Nat
  start : Nat
  deriving Lean.ToExpr

def prepare (q : Site) (h : World) : Option (Frame × World) := do
  let (x,t) ← create true [q.letter] [103] h
  let u ← put t x.id lastKey (.primitive (number q.start))
  return (x,u)

def Prepared (q : Site) (h : World) (x : Frame) (u : World) :=
  ∃ t, Created true [q.letter] [103] h x t ∧
    Objects.Set getter t x.id lastKey (.primitive (number q.start)) (.object x.id)
      3 (.normal true,u)

theorem prepared (ok : prepare q h = some (x,u)) : Prepared q h x u := by
  obtain ⟨⟨y,t⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,write,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact ⟨t,created made,written write⟩

def invoke (x : Frame) (s : Text) (h : World) : Option (ObjectId × World) := do
  let u ← StringTrim.locate Method.matching.site h (text s)
  let (.normal (some (.object i)),t) ←
    run .es2025 (protocol x) (Method.matching.request s x.id) u | none
  return (i,t)

structure Matched (x : Frame) (s : Text) (h : World) (i : ObjectId) (t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved Method.matching.site h (text s) u ∧
    Executed .es2025 (protocol x) (Method.matching.request s x.id) u
      (.normal (some (.object i)),t)
  regexp : ∃ before v, getV (protocol x) before (Method.matching.request s x.id) =
      some (.normal (.object StringFlags.matcher),v) ∧
    Objects.RegExpMatches.Executed (library x) v (.object x.id)
      (text s) (.normal (.object i),t)

theorem matched (ok : invoke x s h = some (i,t)) : Matched x s h i t := by
  obtain ⟨u,lookup,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sent,done⟩ := Assign.bind_some_iff.mp more
  split at done
  next =>
    cases done
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨before,fn,v,link,_,_,call⟩ := ran.returned
    refine ⟨⟨u,StringTrim.located lookup,ran⟩,before,v,?_⟩
    change dispatch x v fn (.object x.id) [text s] = _ at call
    rw [dispatch] at call
    split at call
    next same => subst fn; exact ⟨link,Objects.RegExpMatches.run_iff.mp call⟩
    next => cases call
  next => cases done

end JsProof.Test262.RegExpGlobalUpdate
