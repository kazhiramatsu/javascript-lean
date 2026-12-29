import ObjectIteratorProposalGroupLaws

/-! Only the grouping branch can suspend the iterator at a normal yield.
A successful helper next returning done=false builds two distinct objects.
The array is fresh even for overlapping windows with equal contents. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Proposal.Group
open Helper (phase Memory)
variable {S : Type} {m : Machine S} {h : Memory S} {saved : Option Cursor}
  {out : Output S}

def Presents (m : Machine S) (out : Output S) : Prop :=
  out.2.2.extra.phase = .suspendedYield none →
    ∃ (items : List Value) (arr : Object) (before : Memory S), ∃ i t j u,
      Arrays.literal (some m.arrayProto) (items.map some) = some arr ∧
      before.allocate arr = (i,t) ∧ before.node i = none ∧ t.node i = some arr ∧
      IteratorResult.Created (phase t (.suspendedYield none)) m.resultProto (.object i) false j u ∧
      i ≠ j ∧ out.2 = (.normal (.object j),u)

theorem demanded_array (ran : Demanded m h saved out) : Presents m out := by
  cases ran with
  | exhausted => intro eq; cases eq
  | @observed c z _ visited yields =>
    obtain ⟨answer,t⟩ := z
    cases answer with
    | typeError | throwValue => cases yields; intro eq; cases eq
    | normal a =>
      cases a with
      | found => cases yields
      | endOfInput => cases yields; intro eq; cases eq
      | yieldArray xs c =>
        obtain ⟨arr,i,u,j,v,lit,wrote,absent,present,fresh,ne,eq⟩ := fresh_output yields
        exact fun _ => ⟨xs,arr,t,i,u,j,v,lit,wrote,absent,present,fresh,ne,congrArg Prod.snd eq⟩

theorem resumed_array (ran : Resumed m h saved .next out) : Presents m out := by
  cases ran with
  | busy run =>
    intro eq
    have e := run.symm.trans eq
    cases e
  | stopped ended =>
    intro eq
    have e := ended.symm.trans eq
    cases e
  | first _ ran | next _ ran => exact demanded_array ran

end JsProof.Objects.Iteration.Proposal.Group
