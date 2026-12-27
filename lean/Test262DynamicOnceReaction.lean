import Test262DynamicOncePromise

/-!
The first pair may settle in either order with either position of the first collector job. The adoption job always precedes resumption of the user callback. The time of the first await settlement relative to adoption is over-approximated. The fourth import is absent when the first await ripens. Both assertion outcomes are covered with and without an attached observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open ModuleImportSpace (namespaceValue result)
open ModuleDynamic (returned)

structure Schedule where
  reverse : Bool
  together : Bool
  early : Bool
  deriving Repr

structure Paused (i : Nat) (b : Batch) (early : Bool) (l w u : Engine) : Prop where
  started : launch b = some l
  adopting : l.queue = [(.adopt,.fulfilled (.promise i))]
  first : l.lookup (i+1) = some (.pending [.resume false])
  firstWait : waiting i early l = some w
  waiting : w.queue = [(.resume false,namespaceValue)]
  forwarder : w.lookup i = some (.pending [.forward])
  beforeSecond : w.lookup (i+3) = none
  suspended : resumeFirst w = some u
  resumed : u.lookup (i+1) = some (.settled namespaceValue)
  second : u.lookup (i+3) = some (.pending [.resume true])
  empty : u.queue = []

theorem paused {observe b} {s : Schedule}
    (ready : paired observe s.reverse s.together = some b) :
    ∃ l w u, Paused (inner observe) b s.early l w u := by
  obtain ⟨reverse,together,early⟩ := s
  cases observe <;> cases reverse <;> cases together <;> cases early <;> cases ready <;>
    exact ⟨_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

structure Reported (observe passed : Bool) (r : Report) : Prop where
  emitted : r.notices = if observe then [result passed] else []
  consumed : r.state.lookup (inner observe+3) = some (.settled namespaceValue)
  handler : r.state.lookup (inner observe) = some (.settled (result passed))
  assimilated : r.state.lookup (inner observe+2) = some (.settled returned)
  chain : r.state.lookup 5 = some (.settled (result passed))
  empty : r.state.queue = []
  rejected : r.state.unhandled = if !observe && !passed then [5] else []

theorem reported {observe b} {s : Schedule}
    (ready : paired observe s.reverse s.together = some b) (passed : Bool) :
    ∃ r, proceed observe s.early passed b = some r ∧ Reported observe passed r := by
  obtain ⟨reverse,together,early⟩ := s
  cases observe <;> cases reverse <;> cases together <;> cases early <;>
    cases passed <;> cases ready <;> exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

structure Lane (observe passed : Bool) (s : Schedule) (r : Report) : Prop where
  phases : ∃ b, paired observe s.reverse s.together = some b ∧
    Joined observe s.reverse b ∧ (∃ l w u, Paused (inner observe) b s.early l w u) ∧
    proceed observe s.early passed b = some r
  terminal : Reported observe passed r

theorem lane (observe passed : Bool) (s : Schedule) : ∃ r, Lane observe passed s r := by
  obtain ⟨b,ready,h⟩ := joined observe s.reverse s.together
  obtain ⟨r,continued,done⟩ := reported (s := s) ready passed
  exact ⟨r,⟨b,ready,h,paused (s := s) ready,continued⟩,done⟩

theorem Lane.unique {observe passed s left right}
    (a : Lane observe passed s left) (b : Lane observe passed s right) : left = right := by
  obtain ⟨_,hl,_,_,a'⟩ := a.phases
  obtain ⟨_,hr,_,_,b'⟩ := b.phases
  cases Option.some.inj (hl.symm.trans hr)
  exact Option.some.inj (a'.symm.trans b')

theorem Lane.unhandled {s r} (bad : Lane false false s r) :
    r.notices = [] ∧ r.state.unhandled = [5] :=
  ⟨bad.terminal.emitted,bad.terminal.rejected⟩

theorem Lane.observed {s r} (ok : Lane true true s r) :
    r.notices = [returned] ∧ r.state.unhandled = [] ∧ r.state.queue = [] :=
  ⟨ok.terminal.emitted,ok.terminal.rejected,ok.terminal.empty⟩

theorem Lane.internal {s r} (ok : Lane false true s r) :
    r.notices = [] ∧ r.state.unhandled = [] ∧ r.state.queue = [] :=
  ⟨ok.terminal.emitted,ok.terminal.rejected,ok.terminal.empty⟩

end JsProof.Test262.DynamicOnce
