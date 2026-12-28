import Test262RegExpNumberSplitParts
import ObjectRegExpSplitEntry

/-! The checkpoint path calls the same GetMethod, species query
and conversion algorithms as the single-pass implementation.
The equality includes array identity and the entire final heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNumberSplit
open Objects
open StringScripts (State)
open RegExpTextSeparator (make ops request library splitId)
open RegExpSplit.Entry (Input Check launch initial conclude)
open Strings.Protocol (getV)

structure Session where
  engine : RegExpSplit.Ops State
  input : Input State

def setup (a : Program) (c : Checkpoint) : Option Session := do
  let (p,i,r) ← make a.re RegExpNumberSplit.initial
  let h ← loan r.heap
  let t ← RegExpTextSeparator.lookup h (receiver c.value)
  let lim ← limit t a.code
  let v := Objects.Value.primitive (.text c.text)
  let (.normal method,u) ← getV (library r.scope a.re p) t (request v i lim) | none
  if method = .object splitId then
    let op := ops r.scope a.re p
    let b ← launch op u i v lim
    return ⟨op,b⟩
  else none

def Session.first (x : Session) := RegExpSplit.Entry.initial x.input
def Session.step (x : Session) :=
  RegExpSplit.step (x.engine.exec x.input.matcher) x.input.q

def Session.endAt (x : Session) (a : Program) (frame : Check State) : Option Bool := do
  let (.normal (.object array),h) ← conclude x.engine x.input frame | none
  if (h.node array).isSome then return RegExpMatch.resolve h (observations array a.expected)
  else none

theorem linked (ok : setup a c = some x) : rest a c = x.endAt a x.first := by
  obtain ⟨⟨p,i,r⟩,new,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,copy,next⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨t,read,more⟩ := Assign.bind_some_iff.mp next
  obtain ⟨lim,bound,afterLimit⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,symbol,invoke⟩ := Assign.bind_some_iff.mp afterLimit
  split at invoke
  next fn u =>
    split at invoke
    next yes =>
      subst fn
      obtain ⟨b,ready,hit⟩ := Assign.bind_some_iff.mp invoke
      cases hit
      rw [rest,new]
      dsimp only [Bind.bind,Option.bind]
      rw [copy]
      dsimp only [Option.bind]
      rw [read]
      dsimp only [Option.bind]
      rw [bound]
      dsimp only [Option.bind]
      rw [RegExpTextSeparator.split,ite_eq_right (by intro bad;cases bad)]
      dsimp only
      rw [symbol]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left rfl,RegExpSplit.Entry.started ready]
      unfold Session.endAt Session.first
      dsimp only
      cases conclude (ops r.scope a.re p) b (RegExpSplit.Entry.initial b) with
      | none => rfl
      | some pair =>
        obtain ⟨value,y⟩ := pair
        cases value with
        | throwValue | typeError => rfl
        | normal v =>
          cases v with
          | primitive | symbol => rfl
          | object array =>
            dsimp only [Bind.bind,Option.bind]
            cases (y.node array).isSome <;> rfl
    next => cases invoke
  next => cases invoke

theorem resumed {x : Session} (hit : PostTest.Piece.chunk x.step k f = some g)
    (a : Program) : x.endAt a f = x.endAt a g := by
  unfold Session.endAt conclude
  unfold Session.step at hit
  rw [PostTest.Piece.resume hit]

end JsProof.Test262.RegExpNumberSplit
