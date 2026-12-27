import Test262ScopeEvalChange

/-!
The order of default expressions is observable. A generator is suspended
only after parameter initialization. Its optional body capture happens
on the first next, before the subsequent observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def Piece.run (a : Piece) (strict : Bool) (p : Activation) (s : Store) : Option Store := do
  let next ← evaluate strict p s a.text
  let saved ← a.save.save next chain
  return saved.put .parameter a.name (some (a.save.cell chain))

def PieceRan (a : Piece) (strict : Bool) (p : Activation) (s t : Store) : Prop :=
  ∃ next saved, Evaluated p s strict a.text next ∧ a.save.save next chain = some saved ∧
    t = saved.put .parameter a.name (some (a.save.cell chain))

theorem piece_ran {a : Piece} {strict p s t} (ok : a.run strict p s = some t) :
    PieceRan a strict p s t := by
  rw [Piece.run] at ok
  obtain ⟨next,changed,ok⟩ := Defaults.splitBind ok
  obtain ⟨saved,stored,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨next,saved,evaluated changed,stored,rfl⟩

def bodyCapture (s : Store) : Option Capture → Option Store
  | none => some s
  | some c => c.save s chain

structure Report where
  first : Store
  ready : Store
  final : Store

def Activation.run (p : Activation) (strict : Bool) : Option Report := do
  let _ ← p.target.ticket none
  let first ← p.first.run strict p p.base
  let ready ← p.second.run strict p first
  let entry ← ParameterScope.deliver p.target.status p.target.deferred ready
  let final ← bodyCapture entry p.body
  return ⟨first,ready,final⟩

structure Executed (strict : Bool) (p : Activation) (r : Report) : Prop where
  dispatch : ∃ ticket, ParameterScope.Dispatch p.target none ticket ∧ ticket.input = some .undef
  first : PieceRan p.first strict p p.base r.first
  second : PieceRan p.second strict p r.first r.ready
  entry : ParameterScope.deliver p.target.status p.target.deferred r.ready = some r.ready
  body : bodyCapture r.ready p.body = some r.final

theorem executed {p : Activation} {strict r} (ok : p.run strict = some r) :
    Executed strict p r := by
  rw [Activation.run] at ok
  obtain ⟨ticket,issued,ok⟩ := Defaults.splitBind ok
  obtain ⟨first,one,ok⟩ := Defaults.splitBind ok
  obtain ⟨ready,two,ok⟩ := Defaults.splitBind ok
  obtain ⟨entry,go,ok⟩ := Defaults.splitBind ok
  obtain ⟨final,body,done⟩ := Defaults.splitBind ok
  cases done
  have dispatch := ParameterScope.dispatched issued
  have same := (ParameterScope.delivered go).2
  rw [same] at go body
  exact ⟨⟨ticket,dispatch,dispatch.argument⟩,piece_ran one,piece_ran two,go,body⟩

theorem PieceRan.positive {a : Piece} {strict p s t text} (ok : PieceRan a strict p s t)
    (used : a.text = some text) :
    ∃ d, Inner.Parsed text d ∧ d.name = p.outer := by
  obtain ⟨_,_,did,_,_⟩ := ok
  rw [used] at did
  cases did with
  | isolated obs named _ => exact ⟨_,obs.1,named⟩
  | caller obs named _ => exact ⟨_,obs.1,named⟩

theorem executed_source {strict p r} (ok : Executed strict p r) (valid : p.valid = true) :
    ∃ text d, Inner.Parsed text d ∧ d.name = p.outer ∧
      ((p.first.text = some text ∧ p.second.text = none) ∨
       (p.second.text = some text ∧ p.first.text = none)) := by
  rw [Activation.valid] at valid
  repeat rw [Bool.and_eq_true] at valid
  have different : p.first.text.isSome ≠ p.second.text.isSome :=
    of_decide_eq_true valid.1.1.1.1.1.1.2
  cases first : p.first.text with
  | none =>
    cases second : p.second.text with
    | none => rw [first,second] at different; exact False.elim (different rfl)
    | some text =>
      obtain ⟨d,did,named⟩ := ok.second.positive second
      exact ⟨text,d,did,named,.inr ⟨rfl,rfl⟩⟩
  | some text =>
    cases second : p.second.text with
    | some other => rw [first,second] at different; exact False.elim (different rfl)
    | none =>
      obtain ⟨d,did,named⟩ := ok.first.positive first
      exact ⟨text,d,did,named,.inl ⟨rfl,rfl⟩⟩
end JsProof.Test262.ScopeEval
